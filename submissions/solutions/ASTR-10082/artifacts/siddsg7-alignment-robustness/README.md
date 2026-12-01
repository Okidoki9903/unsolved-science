# How much extra quadrupole would change the CMB alignment?

In the public WMAP nine-year ILC map, the preferred quadrupole and octopole axes are 3.16° apart. In the Planck 2015 SMICA map they are 11.24° apart. Holding each octopole fixed, the least RMS quadrupole perturbations that can increase the separation to 30° are approximately **2.354 μK** and **2.055 μK**. The Planck 2013 low-resolution Commander-Ruler mean map already has a 34.11° separation. Its ten released `CMB-Sample` fields span 26.94° to 43.87°, and seven already exceed 30°.

| Delivered full-sky temperature product | Separation | Minimum added RMS for 15° (μK) | 30° (μK) | 45° (μK) |
| --- | ---: | ---: | ---: | ---: |
| WMAP nine-year ILC | 3.16° | 1.176–1.178 | 2.353–2.355 | 2.897–2.899 |
| Planck 2013 Commander-Ruler low-resolution mean | 34.11° | 0 | 0 | 0.836–0.838 |
| Planck 2015 SMICA | 11.24° | 0.443–0.445 | 2.053–2.055 | 3.102–3.104 |

The map comparison uses the delivered full-sky temperatures. It includes any foreground processing or filled pixels already present in those products. The published significance studies used their own masking, inpainting, and dipole-quadrupole correction conventions. The ten consecutive Commander-Ruler samples are draws from the same reconstruction and concern uncertainty within that product. They provide no independent-sky significance test. [WMAP archive](https://lambda.gsfc.nasa.gov/product/wmap/dr5/ilc_map_get.html) · [Planck 2013 Commander-Ruler archive](https://irsa.ipac.caltech.edu/data/Planck/release_1/all-sky-maps/previews/COM_CompMap_CMB-commrul_0256_R1.00/index.html) · [Planck 2015 archive](https://irsa.ipac.caltech.edu/data/Planck/release_2/all-sky-maps/matrix_cmb.html) · [Planck alignment analysis](https://doi.org/10.1051/0004-6361/201321534)

## Sharp perturbation for a fixed axis

Write the quadrupole temperature as \(T_2(n)=n^TQn\), where \(Q\) is real symmetric and traceless. Use the axes that maximize angular momentum dispersion, as in the Planck alignment analysis. In the principal-axis frame of \(Q\), an infinitesimal rotation about axis \(i\) changes the temperature by a pattern whose squared norm is proportional to \((\lambda_j-\lambda_k)^2\), where \(j,k\) are the other two indices. The three derivative patterns are orthogonal. The maximizing direction is consequently the eigenvector of the middle eigenvalue. For the octopole, the script obtains the axis from the largest eigenvector of \(\operatorname{Re}\langle L_i a,L_j a\rangle\) using the standard ladder matrices. This harmonic calculation is also run on the quadrupole as an independent axis check.

For a proposed middle axis \(v\), express \(Q\) in any orthonormal frame ending in \(v\). Let \(B\) be its leading \(2\times2\) block, \(b\) its two off-block entries, and \(c\) its final diagonal entry. Write \(l\le h\) for the eigenvalues of \(B\). The squared Frobenius distance to the nearest traceless tensor with middle axis \(v\) is

\[
d_Q(v)^2=2\|b\|^2+\tfrac12\bigl[\max(l-c,c-h,0)\bigr]^2.
\]

Making \(v\) an eigenvector requires deleting the off-block entries. For given replacement eigenvalues, the nearest new \(B\) can use the old eigenvectors, by maximizing the cross term in the squared Frobenius distance. If \(c\) lies outside \([l,h]\), the violated pair moves to its common mean. This is the orthogonal projection onto the violated ordering half-space, it preserves the trace, and it satisfies the remaining ordering constraint. This constructs a minimizer. Degenerate minimizers give infima for simple middle axes because the fixed oriented eigenbasis admits arbitrarily small trace-preserving eigenvalue splits.

## Global angle threshold

Let \(o\) be the fixed unit octopole axis and take an angle threshold \(\theta\) greater than the unperturbed acute axis separation, up to 90°. It suffices to minimize \(d_Q(v)\) on the circle \(v\cdot o=\cos\theta\). To see this, interpolate in tensor space from \(Q\) to any proposed perturbation. A simple middle axis varies continuously as an unoriented line and therefore crosses the circle on the way to an angle at least \(\theta\). If the interpolation instead reaches a repeated eigenvalue, the perturbation norm is at least \(g/\sqrt2\), where \(g\) is the smaller adjacent gap in \(Q\). The lower bound follows by projecting the two neighboring ordered eigenvalues to equality and using the Frobenius eigenvalue distance inequality. Averaging the closest pair attains that bound. The corresponding two-dimensional eigenspace contains the original middle axis and a direction perpendicular to \(o\). It thus contains a direction on the target circle, so allowing degeneracy gives a circle candidate no more expensive than that bound.

The replay evaluates 65,536 evenly spaced azimuths on the circle. Rotating a candidate set about \(o\) gives the corresponding set of tensors for the next azimuth. Applying that rotation to \(Q\) changes it in Frobenius norm by at most \(2\|Q\|_F\) times the azimuth increment in radians. The distance to a fixed closed set is 1-Lipschitz. Subtracting \(2\|Q\|_F\pi/65536\) from the smallest grid value therefore provides a lower bound. The script constructs a tensor realizing the upper bound and checks its eigenvalue ordering and target angle. The Frobenius bounds convert to sky RMS by multiplying by \(\sqrt{2/15}\), using the spherical fourth moment. The widest nonzero enclosure is 0.00124 μK at the displayed precision. These are analytic grid bounds evaluated in double precision.

## Checks and interpretation

- The three baseline maps and ten sample fields were projected onto \(\ell=2,3\) after nested averaging to HEALPix \(N_{\rm side}=64,128,256\). Across all 13 fields the maximum spread over resolutions in the baseline angle was under 0.01°. The analysis uses 256 for its primary values.
- The verifier checks 24 rotated synthetic cases against a closed form. With the starting middle axis as the reference and closest adjacent gap \(g\), the optimal Frobenius cost is \(g\sin(2\theta)/\sqrt2\) up to 45° and \(g/\sqrt2\) thereafter. At tilt \(\theta\), the off-block norm squared is the variance of the old eigenvalues under weights given by the squared axis coordinates. It is at least \(g^2\cos^2\theta\sin^2\theta\), attained by rotating toward the adjacent eigenvector with gap \(g\). The middle ordering holds up to 45°, after which the closest degeneracy gives the infimum.
- An additional axisymmetric template directed along the measured solar dipole was tested at coefficients \(-8,-4,0,4,8\) μK multiplying \((n\cdot d)^2-1/3\). For WMAP and SMICA, the tested template leaves the angle below 14° and 13°, respectively, across that grid. These are added-template sensitivity points. They do not estimate the residual Doppler contribution in any map. The arbitrary quadrupole minimum also permits directions unrelated to the dipole. [Planck solar dipole measurement](https://doi.org/10.1051/0004-6361/201833880) · [Kinematic correction in alignment studies](https://academic.oup.com/mnras/article/449/4/3458/1176123)

The perturbation budget measures conditional robustness of a chosen axis statistic. The octopole is fixed, and the optimization imposes no spatial or instrumental prior on the additional quadrupole. Inferring a cause of the alignment would need a separate model for foregrounds, instrument effects, and sampling variation.

## Replay

Run `python3 verify.py coefficients.json` with NumPy and SciPy. To reproduce the coefficients with Healpy and Astropy, download the three archive products and save them as `wmap.fits`, `commrul2013.fits`, and `smica2015.fits` in a directory. Run `OMP_NUM_THREADS=3 python3 extract_maps.py DIRECTORY wmap commrul2013 smica2015`. The input units, FITS fields, archive names, and file hashes are recorded in `coefficients.json`.
