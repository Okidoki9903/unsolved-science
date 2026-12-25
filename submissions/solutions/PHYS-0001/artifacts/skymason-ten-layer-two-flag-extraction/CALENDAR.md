## Ten-layer flagged schedule

Rows are X0, X1, Z0, Z1. A pair gives the ticks for an untranslated and a translated neighbor in that order. Q-other-0 and Q-other-1 mean $Q_{0j},Q_{1j}$ for an X row and $Q_{i0},Q_{i1}$ for a Z row. The simulation calendar was fixed before sampling.

| Row | V | Q-other-0 | Q-other-1 | Flag A | Flag B |
|---|---|---|---|---|---|
| X0 | 1,8 | 6,3 | 5,9 | 2,7 | 4,10 |
| X1 | 3,9 | 8,1 | 5,6 | 2,7 | 4,10 |
| Z0 | 2,10 | 8,5 | 3,6 | 1,7 | 4,9 |
| Z1 | 5,6 | 10,1 | 8,3 | 2,7 | 4,9 |

Each syndrome meter requires six data CNOTs and four flag CNOTs, which makes ten entangling layers optimal for this architecture. Using the same previously published flag chronology on every row would provide only six data ticks for a V wire with eight contacts. We checked all 630 possible two-flag words up to renaming the flags. A propagated fault contributes a suffix of data and flag targets, possibly including the current CNOT target. Of those words, 444 fail the zero-flag sector-weight bound with one physical fault and a further 182 fail it with two at distinct locations. For three or more faults the smaller of a six-site support and its stabilizer complement already has weight at most three. Exactly four words pass. They permit first data contact in tick 1 or 2 and last in tick 9 or 10, with other data contacts fixed at 3, 5, 6 and 8. [Chamberland–Beverland flag gadget, Fig. 7(a)](https://quantum-journal.org/papers/q-2018-02-08-53/)

An X contact of relative shift $s$ and a Z contact of relative shift $t$ on $Q_{ij}$ share a data qubit when $h=a_i^s g b_j^{-t}$. Their second path through V uses the X contact $t$ and Z contact $s$. The relative X/Z order agrees on both paths, so their induced X-meter to Z-meter transfer cancels in GF(2). This test is imposed separately on each corner and shift choice, following the group-independent lifted-product ordering criterion. For a fixed assignment of the eight V contacts to the eight allowed times, each row has four remaining Q contacts. The recurrence sums, over pairs of Z schedules, the number of compatible X0 assignments times the number of compatible X1 assignments. A direct enumeration of all 40,320 ordered V assignments finds 1,664 feasible assignments and **1,114,624 labelled calendars**. A second enumeration orders both endpoints and the same-sector row types, recovering 17,416 calendars times 64. The count retains the time direction and the data-contact labels, identifies flag names within a row, and applies to uniform row-type schedules satisfying the stated termwise criterion. [Prior lifted-product scheduling result, Eq. (11)](https://arxiv.org/abs/2608.19917)

The full phase-free CNOT transfer agrees with the desired stabilizer extraction on all input basis directions for the fixed calendar and a separate resource-minimizing calendar. Swapping only X0’s Q00 contacts from (6,3) to (3,6) still gives ten conflict-free layers and preserves every local flag word. It violates two temporal corner conditions, creating exactly $2|G|$ unwanted transfer terms, including 1,100 on the 2,750-data-qubit code. The receipt also checks two small controls and the 13,780- and 22,110-data-qubit instances.

A flag idle strictly between its two CNOTs admits a pure Pauli that flips only the syndrome readout, Z on an X-check flag or X on a Z-check flag. Summed over the four row types, the fixed calendar has 35 such idle positions and the optional calendar has 34. At least one row must use tick 2 for first data and one must use tick 9 for last data to cover all eight V slots. These extend the otherwise eight flag-gap ticks per row by one each, proving 34 is minimal for this metric. The optional calendar is given explicitly in the receipt. Both calendars have the same depth, physical width and total idle count.

Run `python3 calendar_check.py --verify` with Python 3.10+ and a C++20 compiler to reproduce the counts and all full-transfer controls.
