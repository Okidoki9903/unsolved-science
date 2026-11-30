# FORM-21844: Open Questions 5 and 6 of Gerth-Hofmann follow from Magnus (1950)

Source note: D. Gerth and B. Hofmann, "A note on open questions asked to analysis and numerics concerning the Hausdorff moment problem", arXiv:2206.04127 (the card's DOI 10.32523/2306-6172-2022-10-1-40-50 is the journal version). `fetch_and_quote_form21844.py` fetches the note and checks the quotes below.

## The questions, as the note states them

- "Open Question 5: Is lim_{n->inf} sigma_i(H_n) = pi for any fixed i, or, if not, what is the behaviour of sigma_i(H_n) as n increases?"
- "Open Question 6: How does ||H - H_n||_{L(l2,l2)} behave as function of n?" The note adds: "we could not find publications on the remainder ... it seems plausible that ||H - H_n|| = pi = ||H||."

Setting (the note's Section 4): H = (1/(i+j-1)) on l2, H_n its n x n section extended by zero rows and columns to an operator on l2. The note itself states "the spectrum of H is purely continuous" and cites W. Magnus, "On the spectrum of Hilbert's matrix", Amer. J. Math. 72 (1950) 699-704.

## The classical fact used

(M) H is a bounded self-adjoint operator on l2 with ||H|| = pi (as the note states, citing Allen et al. [2, Theorem 3.5]), and its spectrum is the interval [0, pi], purely continuous (Magnus 1950; Rosenblum 1958, cited together in Zampaglione's record). In particular H has no eigenvalue, so every point of [0, pi] is in the essential spectrum, and for every nonempty open interval I inside [0, pi] the spectral subspace E_H(I) is infinite dimensional (a finite-dimensional invariant subspace of a self-adjoint operator contains an eigenvector).

## Open Question 6: ||H - H_n|| = pi for every n >= 0

Upper bound. All entries satisfy 0 <= (H - H_n)_{ij} <= H_{ij}, so |(H - H_n)x| <= (H - H_n)|x| <= H|x| coordinatewise and ||H - H_n|| <= ||H|| = pi.

Lower bound. H_n has finite rank, so H - H_n is a finite-rank perturbation of H. By Weyl's theorem the essential spectrum is unchanged: sigma_ess(H - H_n) = sigma_ess(H) = [0, pi]. H - H_n is self-adjoint and bounded, so ||H - H_n|| >= max sigma(H - H_n) >= pi.

Hence ||H - H_n|| = pi for all n, including n = 0. The norm is constant in n; H_n never converges to H in norm.

## Open Question 5: sigma_i(H_n) increases to pi for each fixed i

H_n is a Gram matrix: 1/(j+k-1) = int_0^1 t^(j+k-2) dt. So H_n is positive semidefinite and sigma_i(H_n) = lambda_i(H_n), the i-th largest eigenvalue.

Monotone and bounded. H_n is a principal submatrix of H_{n+1}. By Cauchy interlacing, lambda_i(H_n) <= lambda_i(H_{n+1}). Every Rayleigh quotient of H is at most ||H|| = pi, so lambda_i(H_n) <= pi.

Limit. Fix i and eps > 0. By (M) the spectral subspace E_H([pi - eps, pi]) is infinite dimensional, so it contains i orthonormal vectors v_1..v_i; every unit vector in their span has <Hv, v> >= pi - eps. Finitely supported vectors are dense in l2 and the form <Hx, x> is continuous, so there are finitely supported vectors w_1..w_i, spanning an i-dimensional subspace W of span(e_1..e_N) for some N, with <Hw, w> >= (pi - 2 eps)||w||^2 on W. By the min-max principle, lambda_i(H_n) >= pi - 2 eps for every n >= N. Together with the bound lambda_i(H_n) <= pi, lim_n sigma_i(H_n) = pi. The second half of Open Question 5 ("or, if not, what is the behaviour") does not arise.

## Where the answers are already stated

F. Zampaglione, "Two open questions of Gerth-Hofmann on finite sections of the Hilbert matrix: sigma_i(H_n) increases to pi for every fixed i, and ||H - H_n|| = pi for every n", Zenodo preprint, doi:10.5281/zenodo.22736840, 2026-09-13 (not peer reviewed). Its record says: "OQ5. For every fixed i, sigma_i(H_n) increases strictly and converges to pi." and "OQ6. ||H - H_n|| = pi = ||H|| for every n >= 0", resting on "the spectrum of H is [0,pi], purely absolutely continuous, with no eigenvalue (Magnus 1950; Rosenblum 1958)"; "OQ5 then follows from Cauchy interlacing and the min-max principle".

## What is and is not claimed

- Not new mathematics: the argument above is the short route from (M), Weyl and interlacing; credit goes to Magnus (1950) and Rosenblum (1958) for the spectral facts, as cited in the note and in Zampaglione's record, and to Allen et al. for ||H|| = pi as cited in the note, and to Zampaglione for stating the answers first in print among the sources found.
- Not verified here: (M) itself is taken from the literature (Magnus's 1950 paper is not fetched by the script; the note and the preprint cite it). The script quotes passages; it does not re-prove (M). The one input taken from the literature is Magnus (1950): H has spectrum [0, pi], purely continuous, no eigenvalue. Magnus 1950 was not retrieved or read for this audit (the journal text is not freely retrievable by script). The statement rests on two citing sources: the Gerth-Hofmann note, which cites Magnus as [11] and says the spectrum is purely continuous, and Zampaglione's Zenodo record (not peer reviewed), which gives [0,pi], purely absolutely continuous, no eigenvalue (Magnus 1950; Rosenblum 1958). Everything else in proof.md is derived from that fact.
- Not assessed: Open Questions 1-4 of the note (ill-posedness of the composite operator A) are unaffected by this audit.
