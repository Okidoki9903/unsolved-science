# Four arm shapes on a common hub

Let a triangular cactus be rooted at a vertex \(h\). Each arm starts with one of the triangles through \(h\). Allow a bare arm, an arm with one pendant, an arm with a pendant at each of its two nonhub tips, or a chain of three triangles. In a chain, the middle triangle meets a nonhub tip of the first, and the last meets a fresh tip of the middle. Write \((B,S,D,C)\) for the four counts, so \(N=B+2S+3D+3C\).

**Theorem.** At every positive triangle order \(N\), one partition of the target edge differences into triangle triples works for every such profile. Every labeling puts zero at \(h\) and uses distinct positive labels from the target spectrum. The spectrum is \(1,\ldots,3N\) for \(N\equiv0,1\pmod4\), and \(1,\ldots,3N-1,3N+1\) for \(N\equiv2,3\pmod4\). Each triangle uses one prescribed difference triple, and every triple is used exactly once.

For \(N\ge68\), the ruler construction uses one fixed partition per order. Eight placements combine one ruler with the cap while preserving their two partitions. The proof gives the allocation argument and the integer coefficient checks. [Large-order proof](LARGE.md) · [Large-order replay receipt](large-replay.json)

For \(1\le N\le67\), the finite replay reconstructs 52,338 profiles with at least one chain. The earlier split-tip replay covers the remaining 9,725 profiles. Both use the exact same difference partition at every order with a chain profile. The partition check compares the 65 shared orders directly. [Finite chain certificates](finite/README.md) · [Earlier split-tip certificates](../mixed-windmills/finite/README.md) · [Partition check](check_partitions.py)

Run the replays from this directory with Python 3.10 or later.

```powershell
python -I -B check_large.py
python -I -B check_partitions.py
python -I -B finite/check.py
python -I -B ../mixed-windmills/finite/check.py
```

The connected-component condition after deleting \(h\) also permits a stacked arm with two pendants on one tip. See the theorem that allows all five arm shapes at every positive order. [Five arm shapes](../small-branches/README.md)
