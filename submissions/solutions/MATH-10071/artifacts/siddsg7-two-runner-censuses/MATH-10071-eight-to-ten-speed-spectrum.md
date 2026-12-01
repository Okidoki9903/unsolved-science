# Exact bounded Lonely Runner spectra for eight to ten speeds

December 1, 2026 · MATH-10071, common-start variant

I exhaustively classified speeds with maximum loneliness below \(1/n\) for three finite ranges, where \(n\) is the number of moving speeds and there is one additional stationary runner. The search found **65 primitive sets** for eight speeds through 128, **17** for nine speeds through 96 and **10** for ten speeds through 72. Every exact maximum in these ranges follows Kravitz’s proposed form \(s/(ns+1)\). The only set attaining \(1/(n+1)\) in each bounded range is the consecutive set \(\{1,2,\ldots,n\}\). [Kravitz’s spectrum conjecture](https://escholarship.org/uc/item/3wx931fh) · [Published amendment and counterexamples in other dimensions](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i1p38)

| Moving speeds | Maximum speed | Unordered sets in range, before removing common dilations | Primitive sets below \(1/n\) | Values of \(s\) attained |
| ---: | ---: | ---: | ---: | --- |
| 8 | 128 | 1,429,702,652,400 | 65 | 1–16 |
| 9 | 96 | 1,296,543,270,880 | 17 | 1–10 |
| 10 | 72 | 536,211,932,256 | 10 | 1–7 |

The eight-speed result agrees with the reported three infinite families and 17 sporadic sets in this range. The three families give 48 cases through speed 128. The cutoff-40 control gives the previously reported 29 primitive sets. The nine- and ten-speed lists include nonconsecutive examples. For instance, \(\{1,5,6,7,8,11,13,19,54\}\) has exact maximum \(8/73\), and \(\{2,6,8,9,10,11,13,14,17,19\}\) has exact maximum \(3/31\). The census places no restriction on larger speeds. [Earlier eight-speed classification and scope](https://itsdavis.com/solved-conjectures/results/eight-speed-spectrum/proof/)

## Exact enumeration

At each sampled rational time \(t=a/q\), form the set of speeds in the allowed range with integer residue distance \(\min(av\bmod q, q-av\bmod q)\) strictly below \(q/n\). Any tuple with maximum below \(1/n\) must contain a speed in every such set. The search keeps only minimal sets under inclusion and branches on an as-yet unhit constraint. Every candidate has a unique branch determined by its first member of that constraint. A collection of disjoint unhit constraints requires at least as many unused speeds, which gives another exact pruning rule. Moduli through 160, 126 and 104 give the three sieves. The resulting 205, 50 and 23 survivors include scaled copies. No time-sampling approximation enters the final bounds.

Every positive maximum occurs where two waves with opposite slopes meet, or at the top of one tent-shaped wave. These times have the form \(a/(v_i+v_j)\), allowing \(i=j\). Comparing integer residues at every such time gives the exact maximum over a half-period. An independent implementation builds each piecewise-linear distance wave, intersects its affine segments with every other wave and evaluates the lower envelope. It agrees for every reported primitive set and for an exhaustive control over 3,384 small primitive combinations, including tests at both strict and inclusive boundaries.

## Reproduction

The C++17 search uses exact integer arithmetic. `verify_census.py` is a separate standard-library Python checker for the saved values. The full search can take several minutes.

```sh
c++ -std=c++17 -O3 -o cover_search cover_search.cpp
./cover_search 8 128 160 1 8 lt > replay-8.tsv
./cover_search 9 96 126 1 9 lt > replay-9.tsv
./cover_search 10 72 104 1 10 lt > replay-10.tsv
python verify_census.py --binary ./cover_search replay-8.tsv replay-9.tsv replay-10.tsv
```
