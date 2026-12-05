# Exact finite minimum overlaps at orders 34 and 63

For a balanced partition of the integers from 0 through $2n-1$ into $A$ and $B$, count the pairs $(a,b)\in A\times B$ with $a-b=d$ at each signed distance. Write $M(n)$ for the smallest possible maximum count. This package checks **$M(34)=14$** and **$M(63)=25$**. The original question asks about the limit of $M(n)/n$. [Erdős problem 36](https://www.erdosproblems.com/36)

| Order | Upper word | Verified lower bound and enumeration |
|---:|---|---|
| 34 | [68-letter word](order34/upper.json) | [Two surviving moment intervals](order34/README.md) |
| 63 | [126-letter word](order63/upper.json) | [Mathematical argument and 16-pair prefix search](order63/README.md) |

The matrix verifier checks the words by counting all ordered differences. Assuming a cap one smaller, it proves inequalities for the reflection-symmetric and reflection-antisymmetric components of a signed word. Lower triangular integer matrices turn those inequalities into a sum of squares that can be charged one row at a time as the outer pairs of letters are chosen. Linear equations modulo two recover the remaining assignments. The complete argument is given in the [order-63 proof](order63/README.md). The same argument applies at order 34 with its own weights and moment intervals.

## Replay

From this directory run the following with Python 3.10 or later and PowerShell 7 on .NET 7 or later. Only the Python standard library and the C# compiler included with PowerShell are required.

```powershell
python -B verify.py 34
python -B verify.py 63
pwsh -NoProfile -File check.ps1 -Order 34
pwsh -NoProfile -File check.ps1 -Order 63
python -B controls.py
```

The two enumeration commands print one JSON object per surviving interval in ascending order. A completed exclusion has `"complete":true` and `"hits":[]`. The production commands put no practical node or time cutoff on these searches. The checks are single-threaded. [Matrix verifier](verify.py) · [Enumeration source](Sphere.cs) · [Small exhaustive and corrupted-input controls](controls.py)
