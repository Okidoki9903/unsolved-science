# Finite certificates for five rooted triangle branches

This archive covers orders 6 through 67 for profiles with at least one stack and one chain. All branches meet at the common hub, which has label zero. In the profile `(B,S,D,P,C)`, the five counts refer to these branches.

| Count | Branch |
|---|---|
| `B` | One triangle at the hub |
| `S` | One triangle at the hub with a pendant at one tip |
| `D` | One triangle at the hub with one pendant at each tip |
| `P` | One triangle at the hub with two pendants at the same tip |
| `C` | A three-triangle chain that starts at the hub |

The order is \(N=B+2S+3(D+P+C)\). At ordinary orders the edge differences are \(1,\ldots,3N\). At orders congruent to 2 or 3 modulo 4, the vertex labels omit \(3N\) and the edge differences are \(1,\ldots,3N-1,3N+1\).

## Run the checker

Keep [check.py](check.py) and [five-shapes.json.gz](five-shapes.json.gz) in the same directory. The checker uses the Python standard library and reads the archive beside the script.

```powershell
. C:\myenv\Scripts\Activate.ps1
python -I -B check.py
```

Run a short replay or obtain the 67 labeled triangles for one profile.

```powershell
python -I -B check.py --first 6 --last 12
python -I -B check.py --profile '1,0,0,12,10'
```

The replay verifies the difference partition and recovers the branch shapes of every seed from the actual triangle incidences. It enumerates concrete replacements for whole branches. A replacement can use labels from its original branch and unused labels reserved for that branch alone. The checker verifies the local differences and branch shapes, then combines choices by their counts. The reserved label sets are disjoint, so each combined choice gives a labeled cactus. The profile command constructs the chosen triangles explicitly and checks their combined vertex labels, edge differences, and branch counts again.

## Archive and boundary cases

The archive contains one difference partition per order and a collection of seed labelings. A seed is base64 data with one unsigned little-endian 16-bit integer per triangle. For the difference triple \((a,b,a+b)\), an integer \(2x+f\) denotes the labels \((x,x+a,x+a+b)\) when \(f=0\), and \((x,x+b,x+a+b)\) when \(f=1\).

The three boundary archives cover all profiles with \(P=0\) or \(C=0\) through order 67. Each has its own checker in the linked directory.

- When both counts are zero, use the bare, single, and split certificates. [Split archive](../../mixed-windmills/finite/finite.json.gz) · [Checker](../../mixed-windmills/finite/check.py)
- When \(P=0\) and \(C>0\), use the chain certificates. [Chain archive](../../depth-three-mixtures/finite/depth-three.json.gz) · [Checker](../../depth-three-mixtures/finite/check.py)
- When \(C=0\) and \(P>0\), use the stack certificates. [Stack archive](../../stacked-windmills/finite/stacks.json.gz) · [Checker](../../stacked-windmills/finite/check.py)

The complete replay verifies all 214,940 profiles with both a stack and a chain. [Replay receipt](replay.json) · [Partition comparison across the four archives](check_partitions.py)
