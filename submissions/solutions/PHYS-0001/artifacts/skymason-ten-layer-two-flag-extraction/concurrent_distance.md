# Distance under concurrent flagged extraction

One faulty CNOT may append any joint two-qubit Pauli. Each idle, preparation or readout fault affects one wire or one readout bit. Each meter and its two measured flags are private to a check within a round. Each flag has its own detector. The circuit uses fresh ancillas each round and passive Pauli-frame processing. The distance counts faulty physical locations, even when their Pauli choices are correlated.

The ideal circuit must measure the intended commuting checks without changing their joint eigenspaces. The replay checks the complete CNOT permutation on all wires. Data acquire the X check incidences from the X meters, Z meters acquire the Z checks of the input data, and all other coordinates are unchanged. Equality on all computational basis vectors suffices because CNOTs introduce no phases. With the given preparations and readouts this measures both sets of stabilizers.

## A data error cannot spread into a foreign flag

An X meter controls every one of its CNOTs, so an X fault there can reach its later data sites and flags. An X error already on shared data can reach a Z meter, but it arrives on the target of every gate involving that meter. It stays there. An X error entering from a Z-check flag also stops at the Z meter. The reversed propagation rule gives the Z-component result. Thus an arbitrary interleaving can alter syndrome outcomes, but each row produces its own flag flips and its own contribution to terminal data. Separate syndrome and flag register resets cut ancillary paths between rounds.

## The local budget

Let k be the onset cut of a data suffix, counted in completed data gates. A spreading meter toggle on a data CNOT may also toggle that data site, giving either adjacent cut. A toggle on a flag CNOT may also flip that flag. The possible flag masks for either case follow by walking the local gate order. F1 contributes bit 1 and F2 bit 2.

| Row | k=0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| X0, X1 | 0 | 0,1 | 1,3 | 3 | 2,3 | 2 | 0,2 |
| Z0 | 0,1 | 1 | 1,3 | 3 | 2,3 | 0,2 | 0 |
| Z1 | 0 | 0,1 | 1,3 | 3 | 2,3 | 0,2 | 0 |

Multiplication by the row stabilizer complements its six-site spreading component. A zero-flag single fault has reduced weight at most one. Two toggle faults can exceed reduced weight two only for cuts separated by three. Their mask sets are disjoint in every row, so their combined flag cannot vanish. With one toggle and a direct data fault, a zero flag requires the toggle alone to have reduced weight at most one. With one toggle and a direct flag fault, the three-site suffix has both flags raised and cannot be hidden. Two direct faults affect at most two data sites. At three or more faults, every support on the check already has reduced weight at most three. The opposite Pauli component contributes at most one data site per local fault. Consequently, v local faults with zero flags have representatives of weight at most v in each sector. Each sector may choose its own representative.

## Whole-memory distance

Assign each gate or ancilla fault to its owning row and time. A data-only idle or boundary fault contributes a singleton. Zero detectors imply zero flags for *each* row. Adding the local representatives gives a representative of the final Pauli component of weight at most the total fault count, including the terminal readout faults.

For Z memory let e denote final X-component readout deviations and let $m_t$ denote deviations in the Z-check readouts. The initial detector $m_1$, intermediate differences $m_t+m_{t-1}$ and terminal detector $H_Ze+m_R$ sum to $H_Ze$. If all detectors vanish and an encoded Z observable flips, e is in the kernel of $H_Z$ and outside the rowspace of $H_X$. At least $d_X$ physical faults are required. Placing any minimum X logical entirely in independently faultable final Z readouts attains that cost whenever the tracked observables detect it. A complete set of logical observables does. The dual argument gives $d_Z$ for X memory. The proof applies to any positive number of complete rounds.

The replay checks every local unflagged support, the full ideal transfer and all one-round data/flag propagation cones. It also injects mixed Pauli faults into the four-round physical Stim circuit. Its tests compare stabilizer classes and detector parities, allowing ideal raw records to vary. Run `python3 interleaved_paths.py --suite --out replay.json` beside the circuit files. The earlier serial construction is documented in [PR #3897](https://github.com/Okidoki9903/unsolved-science/pull/3897).
