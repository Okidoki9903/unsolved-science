# Eight CNOT layers for a 3,857-qubit nonabelian CSS memory

This is a finite extraction-circuit study on the weight-six [[3857,609,18]] code in upstream PR #3991. It uses its unchanged right-action voltage labels over C29 semidirect C7, from the paired 8-by-19 support pattern credited to the catalog in PR #2114. The public code record reports exact d_Z=18 and d_X=20. This submission does not repeat either large static-distance search or claim any asymptotic result.

## Schedule and proof checks

Each extracted weight-six check uses six data CNOTs and two private-flag CNOTs on its syndrome meter. In this one-meter, one-private-flag architecture, at least eight entangling ticks are necessary since a meter can take part in only one gate in a tick. The attached schedule attains eight. The open and close flag CNOTs cover all central single-meter hook locations, leaving at most one data CNOT outside the interval at either end. Six weight-six data interactions per meter are unchanged; flag incidences and meter/data order are available in calendar_8.json.

The 16 row types reduce the scheduling constraints to 96 data incidences and 32 flag incidences. At the physical level, replay checks every layer for shared wires and checks X-before-Z parity on 12,180 overlapping X/Z row pairs. All layers contain 3,248 CNOTs. The full noiseless Stim circuit has deterministic detector parities in both bases. The padded control inserts two global idles after compact entangling ticks 3 and 5; this preserves data-gate order and the flag arrangement. Over four extraction rounds on 3,857 data qubits, the compact circuit has 76,328 modeled data idles; the padded circuit has 107,184.

## Fault-distance lower bound conditional on the archived static code distances

For the terminal Pauli component relevant to the memory basis, a single location fault either changes at most one data coordinate or induces a Pauli supported within one extracted check. To see why later checks cannot propagate it from data to other data, an X on data can enter a Z meter only as X, which is the component that does not spread through further data CNOTs on that meter. The X-check case is dual for Z. A spreading component created directly on a meter can act only on the remaining members of that check, including the current data endpoint if the gate fault includes it. Modulo the extracted weight-six check stabilizer, it has a representative of weight at most three. The same bound covers initial and terminal data flips.

Linearity gives a representative of weight at most 3t for t modeled circuit faults. If the full detector record vanishes, the measured-basis detectors telescope to zero terminal syndrome. Thus no detector-silent logical can arise for 3t smaller than the corresponding static logical distance. With the archived static distances this gives circuit fault distance at least 6 in X memory and at least 7 in Z memory, not exact circuit distances. An independent four-round Stim detector-error-model audit verified the weight-at-most-three claim in both bases, for both schedules. Each of the four models had 96,425 distinct joint projected signatures; these signatures are not counts of independent physical events. This result does not assert a practical decoder will correct all errors below that distance or establish a threshold.

## Reproduction and limitations

Use the stored calendar to verify, not the incidental solver output from another platform. The generator optionally searches for the schedule using Z3. The public inputs, package pins, replay and per-shot outcomes are linked by the manifest. The simulation scores an error if any of the 609 logical bits is wrong. Decoder calibration is circuit-specific, with the same belief-propagation and three-other-detector conditioning policies in both arms. Random streams are independent, not shot-paired.

### Fixed-bank circuit simulation

At each point there are 80 trials per basis and circuit, or 160 trials per circuit. The 0.25% and 0.30% points were added as exploratory points. The padded circuit is a one-flag timing control, not the two-flag circuit of PR #4138.

| Physical noise | Eight-layer register failures | Padded one-flag failures |
|---|---:|---:|
| 0.15% | 0/160 | 0/160 |
| 0.25% | 7/160 | 42/160 |
| 0.30% | 20/160 | 127/160 |
| 0.40% | 148/160 | 160/160 |
| 0.80% | 160/160 | 160/160 |

At 0.80% the wrong-bit proportions were 50.26% and 49.95%. This is a finite observation about the tested decoder, not a threshold or a ceiling on other decoders.

Install requirements.txt and run `python replay_cover.py` for the frozen-data audit or `python replay_cover.py --rerun` on x86_64 Linux with Bash and sha256sum. The rerun uses pinned public inputs from PRs #3991, #4033 and #4138.

