# Finite mixed-tip windmills

For each triangle order from 1 through 67, the archive supplies one labeling for every triple \((B,S,D)\) of nonnegative integers with \(B+2S+3D=N\). Here \(B,S,D\) count hub vanes with zero, one or two pendant triangles. A vane with two pendants has one at each tip. The hub receives label zero in every certificate.

Each order uses a single partition of the required edge differences into triangle triples. For a Skolem or hooked Skolem pair \((p,q)\) of order \(N\), the corresponding triple is \((q-p,N+p,N+q)\). The checker verifies the complete gap and slot inventories from the stored triples.

The mixed-tip cases at orders 1 through 18 overlap with the earlier universal censuses of triangular cacti. The certificates here use the chosen windmill hub as vertex zero. At orders 14 through 18 they use the same difference partitions as the earlier census. [Earlier computation through 13](https://github.com/Okidoki9903/unsolved-science/pull/2160) · [Fixed partitions through 18](https://github.com/Okidoki9903/unsolved-science/pull/3946)

The checker reconstructs every triangle with no search or solver. It checks the full graph incidences and recovers \((B,S,D)\) from the resulting graph. It also checks distinct vertices and edges and the differences in each triangle. At orders 0 or 1 modulo four the full edge spectrum is \(1,\ldots,3N\). At orders 2 or 3 modulo four it is \(1,\ldots,3N-1,3N+1\) and no vertex has label \(3N\).

Run the replay from this directory with standard Python.

```powershell
. C:\myenv\Scripts\Activate.ps1
python -I -B check.py
```

The [certificate archive](finite.json.gz) contains one gzip-compressed JSON object keyed by order. For each order it records the difference partition and the certificate for each profile. A certificate is a base64 string of unsigned 16-bit little-endian integers, one for each row \((a,b,c)\) of the partition, where \(a+b=c\). For a code \(2x+f\), the triangle is \((x,x+a,x+c)\) when \(f=0\) and \((x,x+b,x+c)\) when \(f=1\). The [replay receipt](replay.json) records the archive SHA-256 and the verified profile count at each order.
