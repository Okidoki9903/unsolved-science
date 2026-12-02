# Degree-six cut paths at the first ten ordinary orders

Every triangular cactus whose cuts induce a path and whose maximum degree is at most six has a graceful labeling from an ordinary Skolem pairing at the orders in the table. These are all orders $n=4m$ with $m\le10$.

| Triangles $n$ | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 | 36 | 40 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Unlabelled shapes | 2 | 12 | 76 | 504 | 3,410 | 23,256 | 159,094 | 1,089,648 | 7,466,468 | 51,170,460 |

For an order $n$ move word, a run of length $r$ corresponds to a joint of degree $2(r+1)$. Thus each eligible graph is encoded by a composition of $n-1$ with parts 1 and 2, up to reversal. The number of compositions is $F_n$, where $F_0=0,F_1=1$. Since $n-1$ is odd, a palindrome must have central part one, leaving a freely chosen half of total $(n-2)/2$. The orbit count is $(F_n+F_{n/2})/2$.

[The base pairs](ordinary_pairs.json) are ordinary Table 3.12, Davies and Skolem layouts and their slot reversals where available. At orders four and eight the small Skolem layouts can also be read directly. Explicit integers are included for every case. The checker verifies each table has edge differences $1,\ldots,3n$. Reversing the slots of the input ordinary pairing sends a row $(W,g)$ to $(4n+1-W+g,g)$. The available signed row turns replace $(W,g)$ by $(W-g,-g)$, preserving all three differences. The candidate tables try the base, one turn, or one turn together with the unit row turn. Each retained table has strictly decreasing widths starting at $3n$.

Starting from endpoints $0,3n$, advance the specified endpoint so the next width is realized. In a row on $[l,r]$ with signed gap $g$, the private vertex can take $l+g$ or $r-g$. Filter out all endpoints and labels outside $[0,3n]$. A matching of rows to distinct surviving choices then gives a graceful labeling with the prescribed incidence. Strictly nested intervals with one changed endpoint ensure that successive equal letters maintain the same joint and every letter change creates a new joint.

The [direct argument](../ORDINARY-INDIVIDUAL.md) covers the larger orders 4 and 8 modulo 12. The [single-row graft](GRAFT.md) covers larger multiples of twelve. Run `python -I -B check_small.py` from this directory. [The wrapper](check_small.py) compiles [the single-thread matcher](Small.cs) in a temporary directory. Windows uses the .NET Framework compiler and Linux uses Mono. The checker fixes the first letter, traverses every word with runs of length at most two and checks the normalized reversal before trying both reading directions. It independently checks the full edge inventory for every derived table and verifies the resulting orbit count against the formula above. Any unmatched word makes the wrapper fail.
