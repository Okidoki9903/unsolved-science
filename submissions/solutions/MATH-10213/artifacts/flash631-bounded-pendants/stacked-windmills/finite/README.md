# Finite windmills with stacked pendants

The archive covers the additional profiles \((B,S,D,P)\) with \(P\ge1\) and \(B+2S+3D+3P=N\) at orders \(1\le N\le70\). Here \(B,S,D,P\) count bare vanes, vanes with one pendant, vanes with one pendant at each tip, and vanes with two pendants at the same tip. The hub has label zero. These labelings use the same difference partition at each order as the split-tip certificates. The [earlier split-tip release](../../mixed-windmills/finite/README.md) covers \(P=0\) for orders 1 through 67. The [split-tip add-on](split-68-70.json.gz) covers \(P=0\) for orders 68, 69, and 70 and is checked in the same replay.

The archive contains seed labelings and a difference partition for each order with a stacked profile. A seed gives one concrete graph. The checker groups its triangles by vane and gives each group an exclusive set of labels. A group may reuse its original labels and take unused labels reserved for that group. Its replacement triangles keep their prescribed differences. A pendant can move to another tip or become a bare hub vane. A second reconstruction pass also allows a different triangle in the same group to become the hub vane. The checker combines the possible group profiles and reconstructs a full labeling for each profile in the required inventory.

Each reconstructed labeling is checked directly for its requested profile, graph incidence, distinct vertices and edges, and the complete edge spectrum. At orders 0 or 1 modulo four the spectrum is \(1,\ldots,3N\). At orders 2 or 3 modulo four it is \(1,\ldots,3N-1,3N+1\), and no vertex has label \(3N\).

From this directory, run the standalone replay with Python's standard library.

```powershell
. C:\myenv\Scripts\Activate.ps1
python -I -B check.py
```

To verify the split-tip add-on by itself, run `python -I -B check.py --split-only`.

The [archive](stacks.json.gz) is JSON compressed with gzip. Each seed is encoded in base64 as one unsigned 16-bit little-endian integer per triangle. A code \(2x+f\) for difference row \((a,b,a+b)\) represents the triangle \((x,x+a,x+a+b)\) if \(f=0\) or \((x,x+b,x+a+b)\) if \(f=1\). The [receipt](replay.json) gives the archive hash and the number of verified profiles by order.
