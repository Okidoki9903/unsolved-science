# Two private-vertex pendants on a triangular snake

Begin with a triangular snake on $n-2$ blocks. Attach one new triangle to the private vertex of each of two different prescribed blocks. Each added triangle meets the old snake in one vertex, and the new triangles are disjoint. This construction has maximum degree four. The two blocks can both have three cut vertices when both are internal.

## Two arbitrary sites in an early interval

Let $n=4m$, with $m\ge60$. Number the snake blocks from zero. A graceful labeling exists for every pair of distinct sites $1\le i<j\le\lfloor m/2\rfloor$. Reversing the snake gives the corresponding sites near its other end. Both attachments are on internal blocks. The bulk construction gives many simultaneous attachments under explicit spacing and congruence conditions. [Bulk construction](ALL.md)

### Adjacent sites

Use the ordinary Skolem pairing in decreasing order of width $w=n+q$, where $(p,q)$ is a pair and $g=q-p$. For each row the required edge differences are $g,w-g,w$. Hold back two rows within the last six, both strictly before the last row. Their depths count backward from the last row, which has depth zero. The exact recipe table gives two depths and an attachment shape for each of the two sites. [Skolem, 1957](https://doi.org/10.7146/math.scand.a-10490) · [Recipe table](recipes.py)

Starting with $[0,3n]$, take each remaining width by shrinking the right and left endpoints alternately. At the rows indexed $2m,2m+1$, and the last original row, place the third point $g$ from the left. At the intermediate late rows take it $g$ from the right. In the first $2m$ rows either point is a candidate. Both attachment sites use the left candidate. A withheld row of width $w$ and gap $g$ adds two labels to its anchor $a$, with offsets $(g,w)$, $(-g,w-g)$, or $(w-g,w)$ according to the recipe.

The proof checks that all six pendant labels are distinct and avoid every endpoint and fixed third point. The candidate sets of flexible rows are disjoint. For each flexible row other than the two hosts, at least one candidate avoids the endpoint labels, the fixed third points, and all six pendant labels. This is enough to choose all remaining labels independently. Alternation makes successive blocks meet at distinct joints, and every withheld pair is used exactly once.

### Other separations

For $j-i\ge2$ use the same core and separation checks, with both sites as independent integer variables. Typically each cap is attached with two new labels above its anchor. The table adjusts the omitted depths and translations for some small separations and for sites near the first block. The arithmetic replay `python -I -B prove_two_sites.py` uses Z3 4.13.3 and tests all unbounded cases for a bad label or uncovered site. It runs 139 adjacent and 115 separated queries. The standard-library replay `python -I -B check_two_sites.py` independently reconstructs the intervals by shrinking alternate endpoints, then checks every early pair at orders 240, 244, 248, 372, 416 and 460. [Arithmetic replay](prove_two_sites.py) · [Literal replay](check_two_sites.py) · [Verification record](../verification.json)
