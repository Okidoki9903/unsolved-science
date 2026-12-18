# Uniform random-time mixing on paths from odd composite prime powers

Contribution by **MattHalloran** with OpenAI Codex assistance for proof development, drafting, and independent AI review. The exact replay uses Python's standard library.

For an odd prime (p) and integer (age 2), put (q=p^a) and (h=(q-1)/2). One bounded probability density for observation time makes the transition matrix of the continuous-time **adjacency** walk on (P_{q-1}) average to the uniform matrix (J/(q-1)). The density can be a mixture of uniform laws on at most (h^2+1) bounded time intervals. The paper constructs the phase law and proves existence of the time density. The interval endpoints, sampling weights, and latest observation time remain unspecified.

The new family extends the previously known eight-site case, with (P_{24}) and (P_{26}) the first additional lengths. The paper credits the earlier (P_8) proof and Kang's supplement for the relative-interior argument that turns phase moments into time intervals. This is a scoped contribution to the question discussed by Coutinho and Guo in §4.2. [Survey §4.2](https://arxiv.org/html/2404.02236v1#S4.SS2) · [Kang, Supplement S4.3](https://arxiv.org/html/2609.14463v1#S4.SS3) · [Earlier \(P_8\) submission](https://github.com/Okidoki9903/unsolved-science/pull/1963)

## Proof and replay

- [Manuscript PDF with embedded replay](manuscript.pdf)
- [Source and replay archive](source-and-replay.zip)

Open the PDF's attachments pane or detach the included `replay-evidence.zip` using Poppler. Then extract it and verify it with the following commands. Python 3.10 or later, Bash, and `sha256sum` suffice for the replay.

```sh
pdfdetach -save 1 manuscript.pdf
unzip replay-evidence.zip -d replay-evidence
cd replay-evidence
sha256sum -c SHA256SUMS
cd evidence
bash replay-check.sh
```

The analytic theorem and the interval-count bound are proved in the manuscript. The replay checks five composite moduli (9,25,27,49,81), plus the prime control (3). At those moduli it checks the cyclotomic relations and ranks, exact phase-law moments, positive Haar weights in the composite cases, and projector cancellation. Across the six cases it checks 2,506 moments and 5,106 matrix entries. It also rejects three deliberately perturbed inputs.
