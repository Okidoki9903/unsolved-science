# How to replay the opposite-center bridge

Write an order in this residue as \(n=4s-1\). The two central moves are different. The [four-piece proof](../FOUR-PIECES.md) reduces a possible failure to a pair of short records. This directory proves coverage for \(s=16\) and every \(s\ge38\). Together with the [smaller censuses](../FINITE.md) and the [equal-center proof](../EQUAL.md), this covers every cut path through 63 triangles and every order in this residue from 151 triangles onward. Opposite-center cases at \(17\le s\le37\) still require a proof.

[Two possible terminal joints and their signed donor labels](PIVOTS.md) gives the unbounded argument. [Splitting the label-matching graph](BOUNDARY.md) gives the finite compression at \(s=16\).

## Reproduction

Run each command in this directory. Python 3.12, the z3-solver Python package, and the C# compiler shipped with .NET Framework or Mono suffice. All runs are single process. The native driver builds the two small C# programs and their inputs inside a temporary directory.

~~~text
python -I -B -O verify.py inventory
python -I -B -O verify.py examples
python -I -B -O verify.py control
python -I -B -O verify.py prefix
python -I -B -O verify.py symbolic
python -I -B -O verify.py finite
python -I -B -O verify.py boundary
~~~

The inventory recomputes all 759 unordered record pairs and the sufficient cutoff for each one. It checks that the proof list covers every required parameter value below its own cutoff. The example command constructs a complete labeled graph in each of the 1,468 ordered records. The control command compares the compressed boundary test with whole-word matching on 49,980 fixed placements. The symbolic command requires an actual UNSAT result for each listed interval. Prefix tests supply an alternative exact contradiction from the integer donor choices. The finite command regenerates each signed word bank. The boundary command handles the remaining order-16 cells by combining two half matchings and checking the residual words directly.

The list in [certificate.json](certificate.json) names proof inputs. Each cell index refers to the zero-based order returned by **donors.cases**. This sorts accepted pairs \(l\le r\) descending by their earlier sufficient cutoff and then lexicographically descending by the two records. A symbolic row records the cell, inclusive parameter interval, last necessary layout group and whether the additional signed-prefix restrictions apply. A prefix row records the cell, interval, largest tested target, known late-prefix length, and whether endpoint parity was used. A finite row gives the parameter, cell, number of checked words and number requiring terminal relocation. The order-16 list identifies the cells passed to the boundary matcher.

For single-core batch replay, the symbolic and boundary commands accept zero-based, half-open positions in their respective proof lists via **--start** and **--stop**. A timed-out Z3 query fails the replay. Rerun that row with a larger **--seconds** value. A nonempty, incompletely expanded bank or any unmatched word also fails. The C# boundary method may skip a particular accelerator when its class limit is reached. All pairs left by those accelerators pass to whole-word matching, and the driver requires zero untested pairs.

The [bridge receipt](receipt.json) records the measured counts, elapsed times, source digests, and the separate provenance of the earlier order-14 and order-15 censuses.
