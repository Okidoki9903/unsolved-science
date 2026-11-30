# An erasure mask with condition number growing for every Fourier interleaver

Ferreira, Santos and Afreixo ask in §4 whether specific non-bursty patterns give poor conditioning for known-location erasure decoding. In the two-channel Fourier-coefficient interleaver, one common mask works for every permutation of the input coefficients. For every odd integer $K\ge3$, take two channels of length $N=2K$, each encoding the same $K$ coefficients. Each channel retains exactly $K$ samples. The maximum cyclic run of erasures is three, each channel alone is injective, and the two-channel observation matrix has condition number at least $K$. The ratio of frame bounds used by the authors is at least $K^2$. [Ferreira, Santos and Afreixo, EUSIPCO 2004, §4, p. 892](https://www.eurasip.org/Proceedings/Eusipco/Eusipco2004/defevent/papers/cr1597.pdf#page=4)

## The two-channel operator

Let $F:\mathbb C^K\to\mathbb C^N$ denote the unitary-normalized inverse Fourier transform after zero padding a block of $K$ consecutive frequency coefficients. Take frequencies $0,\ldots,K-1$ first. For $a\in\mathbb C^K$, set

$$
 (Fa)_j =\frac{1}{\sqrt N}\sum_{k=0}^{K-1} a_k\omega^{jk},
 \qquad \omega=\exp(2\pi i/N).
$$

The two channels send $Fa$ and $FPa$, with $P$ a permutation of the $K$ input coefficients. If $S_J$ restricts time samples to a set $J$, the common-mask observation operator is $Aa=(S_JFa,S_JFPa)$. Its Gram matrix $A^*A$ is Eq. (4) of the earlier paper when $J_1=J_2=J$. The condition number of $A$ is the square root of the ratio of the largest to smallest eigenvalues of $A^*A$. Fourier column normalization makes the Euclidean norm on the coefficient space agree with the norm on the code subspace. [Ferreira and Vieira, IEEE Signal Processing Letters 10(2), pp. 50–52, §§II and IV](https://sweet.ua.pt/pjf/PDF/Ferreira2003b.pdf)

Moving the whole frequency block by an integer multiplies each row by a phase of modulus one, leaving the frame bounds invariant. In particular this covers the published centered frequencies $-M,\ldots,M$, $K=2M+1$. The same witnesses also work on the real code subspace for every coefficient permutation that preserves conjugate symmetry. The all-ones vector has conjugate symmetry, and the single-frequency witness can be taken at zero frequency. A reversal of the Fourier sign conjugates the observation matrix and also preserves all bounds.

## The mask and its conditioning

The retained samples in each channel are

$$
 J=\{2,4,\ldots,2K-2\}\mathbin{\cup}\{K\}.
$$

The sole omitted even site is 0. Between consecutive retained even sites there is at most one consecutive erasure, except around 0, where the only possible longer run is $2K-1,0,1$. Retaining the odd sample $K$ divides one of the other gaps. This gives the cyclic bound of three, at loss density one half.

The rows with indices in $J$ form a square Vandermonde matrix up to the common normalization. Their nodes $\omega^j$ are distinct, so even the first channel recovers all coefficients exactly in exact arithmetic.

Let $u=(1,\ldots,1)$. Every coefficient permutation fixes $u$. At an even row $2r\in J$, the unnormalized sample is $\sum_{k=0}^{K-1}(\omega^{2r})^k=0$, since the ratio is a nontrivial $K$-th root of unity. At $j=K$, it is $\sum_{k=0}^{K-1}(-1)^k=1$ because $K$ is odd. Hence

$$
 \frac{\|Au\|^2}{\|u\|^2}=\frac{2}{NK}=\frac{1}{K^2}.
$$

For a coordinate vector $e_k$, both transmitted signals have constant pointwise modulus $1/\sqrt N$. Its squared gain is $2|J|/N=1$. Taking the two Rayleigh quotients gives the claimed bounds.

The one-channel argument uses the geometric sum and Vandermonde interpolation. The two-channel obstruction uses the same near-null direction for every coefficient permutation, so changing the interleaver cannot eliminate it. The 2003 article analyzes losses concentrated in contiguous blocks. The 2006 continuation compares the empirical conditioning of this two-channel construction with other codes under burst losses. [Vieira, Santos and Ferreira, *Error detection with real-number codes based on random matrices*, §2](https://sweet.ua.pt/pjf/PDF/Ferreira2006d.pdf)

## Verification

The Lean theorem **NonBurstDFT.nonburst_bad_condition** uses the Fourier root defined by the complex exponential, the explicit row map $J$, and an arbitrary permutation of the coefficient indices. It proves first-channel injectivity, the cyclic bound of three consecutive erasures, and $K^2\le\beta/\alpha$ for every valid pair of frame bounds with $\alpha>0$. The finite Fourier sample energy includes the factor $1/N$. The phase and symmetry arguments above cover the centered frequency convention and the real-code corollary.
