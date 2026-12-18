# Zeta ordinates from finite Hermitian matrices built with primes

A collection of finite Hermitian matrices computed using prime powers through **197,852** recovered all **1,068** reference zeta ordinates from height 10 through 1,498. The maximum absolute error was **(1.70\times10^{-5}\)**. With settings fixed, the same construction recovered **1,519 of 1,524** ordinates in the separate interval from 3,000 through 4,500, with maximum matched error **(4.54\times10^{-5}\)** and no extra matches. The reference zeros enter only after the spectra have been computed. [Catalog problem](https://unsolvedscience.org/problems/#MATH-10354) · [Odlyzko's reference tables](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/)

## Hermitian compression

For a window centered at (c\), use the weight (W_c(y)=\operatorname{sinc}^8(0.45(y-c)/8)\), where (\operatorname{sinc}(x)=\sin(x)/x\). The basis functions are (W_c(y)^{1/2}e^{ij\Delta(y-c)}\), for (0\le j<330\) and (\Delta=2\pi/176\). The inner-product matrix (G\) and the first and second multiplication matrices (B,C\) use the values of (1,y-c,(y-c)^2\) against all pairs of basis functions. Their entries are Toeplitz and use only the moments

\[
m_d(s)=\sum_{\gamma}(\gamma-c)^dW_c(\gamma)e^{is(\gamma-c)},\qquad d=0,1,2,\quad s=k\Delta.
\]

The implementation evaluates these sums by the Guinand–Weil explicit formula. It uses the pole terms, the log-gamma derivative, and a finite prime-power sum. The Fourier transform of (W_c\) comes from the density of a sum of eight independent uniforms. Its derivatives give the transform of the first two ordinate moments. Its compact support cuts off the arithmetic input at (\exp(329\Delta+0.45)\). The reference ordinates are absent from every matrix entry. [Guinand–Weil formula](https://link.springer.com/article/10.1007/s00209-021-02820-9)

Project onto the eigenspace of (G\) above (10^{-8}\) of its largest eigenvalue, then whiten that subspace and diagonalize the compression of (B\). This yields a Hermitian matrix in each 50-unit window. Keep the ordinates within that window whose estimated squared residual from (C\) has magnitude at most 0.05. The residual is a numerical filter. For exact moments on the real spectrum, the residual of a normalized Ritz vector bounds its distance to the spectrum. The computation here checks accuracy empirically against the reference table.

| Calculation | Scoring interval | Matches | Missed | Extra | Mean absolute error | Maximum matched error |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 330-mode Hermitian compression | 10–1,498 | 1,068 | 0 | 0 | \(1.05\times10^{-6}\) | \(1.70\times10^{-5}\) |
| 330-mode Hermitian compression | 3,000–4,500 | 1,519 | 5 | 0 | \(1.37\times10^{-6}\) | \(4.53\times10^{-5}\) |
| Different 300-mode compression and tighter residual cutoff | 10–1,498 | 1,019 | 49 | 0 | \(6.70\times10^{-7}\) | \(4.20\times10^{-5}\) |

An independent generalized eigensolver on the archived 330-mode moment matrices accepts the same ordinates in both windows. The two diagonalizations agree within \(4.55\times10^{-13}\) in the first window and \(3.64\times10^{-12}\) in the higher window. The basis and selection thresholds were developed on the lower window. The higher interval measures transfer with those settings fixed.

## Direct prime trace and overlapping peaks

A separate reconstruction computes the Guinand–Weil trace for squared-sinc and fourth-power sinc kernels. Up to ten million, 665,134 prime-power terms contribute. In the first window, the simple squared-sinc peak picker matches 1,055 ordinates, with 1,029 within 0.01. Nearby zeros can make one peak, as shown in the figure. Fitting overlapping unit-strength kernels recovers all 1,068, with maximum error \(9.22\times10^{-6}\). On the higher window, the same fit matches all 1,524, with one extra estimate and two estimates off by more than 0.01. The Hermitian construction uses fewer prime powers and has smaller matched errors on that interval.

| Prime-power limit for the squared-sinc trace | Peak matches within 0.01 | Deblended matches within 0.01 | Extra deblended estimates |
| ---: | ---: | ---: | ---: |
| 100,000 | 772 | 995 | 36 |
| 1,000,000 | 959 | 1,048 | 11 |
| 10,000,000 | 1,029 | 1,068 | 0 |

Direct cosine sums at 41 validation heights agree with the prime FFT to about \(2.6\times10^{-12}\). The calculated squared-sinc traces agree with direct sums of the cataloged zeros to a few parts in \(10^6\) in the first window. The smoother fourth-power traces agree to about \(1.6\times10^{-9}\), with lower peak resolution.

## Scope

Earlier harmonic-inversion work recovered several thousand zeros with higher precision. This artifact tests a finite Hermitian compression with residual diagnostics and a separate out-of-window benchmark. A single arithmetically defined self-adjoint operator with exactly the full spectrum, including multiplicities, remains the Hilbert–Pólya question. The Lean FRO and Mathlib Initiative separately reported verification of Alpöge's proof of the Riemann hypothesis in November 2026. [Main and colleagues](https://arxiv.org/abs/chao-dyn/9709009) · [Joint Lean verification statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

## Reproduction

With Python 3.12, install `requirements.txt`. Download the reference table from Odlyzko's archive only for scoring. Its SHA-256 is `0d17d50f8b2a8bd128219ea03c8bce55d7d947ec8f27d7f56f30973c2e91bad0`.

```sh
curl -fsSL https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros1.gz -o zeros1.gz
python ritz.py first --basis 330 --period 176 --gram-tolerance 1e-8 \
  --variance-tolerance .05 --save-moments
python compare_spectra.py first zeros1.gz --independent
python ritz.py higher --start 3000 --basis 330 --period 176 --gram-tolerance 1e-8 \
  --variance-tolerance .05 --save-moments
python compare_spectra.py higher zeros1.gz --window 3000 4500 --independent
python prime_trace.py trace --maximum 1550 --limits 10000000 --powers 2
python deblend.py trace/trace-10000000-sinc2.npz 16.11809565095832 2 fit \
  --score-against zeros1.gz
```
