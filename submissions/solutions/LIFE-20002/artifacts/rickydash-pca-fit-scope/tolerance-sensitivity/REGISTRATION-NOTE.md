# Registration denominator correction

The immutable preregistration at
`34df480ca8a90b47a62c6f2ed23188300a2acd4d` says the prior NumPy-Gram and
direct-SVD checks changed 26 and 24 of "24,000 human predictions." The correct
denominator is **24,000 prediction contexts across both resources**, of which
12,000 are human. All 26 and 24 changes occurred in those 12,000 human
contexts; no mouse label changed across numerical paths.

This wording correction was identified during independent review after the new
outcomes were computed. It changes neither a registered comparison nor any
result, but it is retained explicitly rather than rewriting the registration.
