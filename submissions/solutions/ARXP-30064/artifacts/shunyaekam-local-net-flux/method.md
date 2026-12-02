# Local and integrated zero flux

Let r=|r⃗|, x be the first Cartesian coordinate, and ρ=e^(−r²)(1+r⁴+x/2)/Z. For all r≥0, 1+r⁴≥ r (split at r=1) and |x|≤r, which gives strict positivity even at the origin. The Gaussian moments give Z=19π^(3/2)/4 because ∫r⁴e^(−r²)d³r=(15/4)π^(3/2) and the x term integrates to zero. Its square root is smooth, normalized, and has finite kinetic energy. It is therefore a one-electron-representable trial density.

On the unit sphere write x=r u where u is the first component of the unit radial direction. The radial derivatives of the base factor and perturbation at r=1 are respectively e^(−1)[4−2(1+1)]=0 and e^(−1)(u/2)[1−2]=−e^(−1)u/2. Dividing by Z yields the normal flux. Reflection of u changes its sign while preserving area, so the surface integral is zero. At the two x-axis poles the normal derivative is nonzero. The exact arithmetic replay checks the polynomial coefficients and Gaussian moment ratio. The example addresses the known implication boundary in [Shahbazian §2.1](https://arxiv.org/pdf/1706.02288v4#page=6). It keeps the stationary Coulomb problem and the gradient-attractor characterization separate. The [open catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/1705) identifies truncated scope without a pointwise negative control.

Run `python3 check.py` from this artifact directory.
