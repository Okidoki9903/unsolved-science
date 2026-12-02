# Several integer powers reproduce the stated hierarchy to the same order of magnitude

The source model reports that φ^91√(3/2) approximates a Planck-to-proton mass ratio of 1.301×10¹⁹ and singles out the exponent 91 for its order of magnitude. This check keeps both the model’s multiplicative prefactor and the comparison target fixed.

Stepping the integer exponent by one changes the prediction by a fixed factor φ. Nine integers, 87–95, are within a factor of ten of the target, and 90–92 are within a factor of two. Under the alternative convention of sharing the target’s base-ten scientific-notation exponent, five different integers pass. The relative error at 91 is approximately 1.9%. More generally, choosing the nearest integer on this log grid puts any positive target within √φ≈1.272 of a grid point, so an order-of-magnitude match alone is a weak discriminator.

This checks spacing and uniqueness on the stated numerical benchmark. A theory may supply a rationale for an exponent independently; these calculations do not assign a significance level or compare physical theories.

Run `python3 verify.py` in this directory. The reproducible output is

```text
factor 10 [87, 88, 89, 90, 91, 92, 93, 94, 95]
factor 2 [90, 91, 92]
same decimal exponent [91, 92, 93, 94, 95]
error at 91 1.906 percent; grid bound 1.27202
```

[Source 1](https://zenodo.org/records/20527510/files/CGT_Unsolved_Problems.pdf) · [Source 2](https://doi.org/10.5281/zenodo.18772500)
