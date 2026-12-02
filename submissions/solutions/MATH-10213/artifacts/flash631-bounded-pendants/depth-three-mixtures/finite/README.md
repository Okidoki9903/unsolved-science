# Finite windmills with three-triangle chains

The certificates use a common hub labeled zero. A profile \((B,S,D,C)\) counts bare vanes, vanes with one pendant, vanes with a pendant at each tip, and three-triangle chains. In a chain the last triangle attaches to a fresh tip of the middle triangle. The profiles satisfy \(B+2S+3D+3C=N\). This archive covers profiles with \(C\ge1\) through order 67. The earlier split-tip certificates cover \(C=0\) and supply the same difference partition at each order. [Earlier split-tip certificates](../../mixed-windmills/finite/README.md) · [Partition check](../check_partitions.py)

The replay constructs each graph from a seed labeling by reserving separate sets of labels for its vanes. Within one vane it can move a pendant, change which triangle meets the hub, or detach a triangle and place it at the hub as an additional bare vane. It combines these local choices and checks a complete labeled graph for every profile. The checks recover the vanes and their attachments from the shared labels, verify every triangle's prescribed difference triple, and check the edge spectrum. Hooked orders omit vertex label \(3N\) and have edge differences \(1,\ldots,3N-1,3N+1\).

Run the standalone standard-library replay from this directory.

```powershell
. C:\myenv\Scripts\Activate.ps1
python -I -B check.py
```

The [archive](depth-three.json.gz) stores the partitions and seed labels in gzip-compressed JSON. Each seed is base64-encoded and uses one unsigned 16-bit little-endian integer per triangle. For the difference row \((a,b,a+b)\), a code \(2x+f\) gives the triangle \((x,x+a,x+a+b)\) if \(f=0\), or \((x,x+b,x+a+b)\) if \(f=1\). The [receipt](replay.json) gives the archive hash and the counts by order.
