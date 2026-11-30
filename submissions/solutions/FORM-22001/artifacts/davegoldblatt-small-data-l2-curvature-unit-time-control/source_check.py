"""The bounded $$L^2$$ L 2 curvature conjecture

This is the main paper in a sequence that together gives a complete proof of the bounded L2 curvature conjecture: the existence time depends only on the L2 curvature norm and a lower bound on the volume radius. The authors note the result is not optimal with respect to the scaling of the Einstein equations. The excerpt poses no residual open question.

Reproduce part (1) of Theorem 2.10 (Section 2.3). Let (M,g) be an asymptotically flat solution of the Einstein vacuum equations with a maximal foliation by space-like level sets Sigma_t of a time function, whose initial slice satisfies ||R||_{L2(Sigma_0)} <= eps, ||k||_{L2(Sigma_0)} + ||grad k||_{L2(Sigma_0)} <= eps and r_vol(Sigma_0,1) >= 1/2. Show there is a universal eps_0 > 0 such that for 0 < eps < eps_0 the L2 norms of R, k and grad k on Sigma_t stay bounded by a constant times eps for 0 <= t <= 1, and the infimum over t of r_vol(Sigma_t,1) is at least 1/4. Success is control that depends on no norm stronger than those in the hypotheses.

The classical theory (Theorem 1.1, p. 2) needs (g,k) ∈ H^s_loc × H^{s−1}_loc with s > 5/2 and rests only on energy estimates and classical Sobolev inequalities. An argument whose bounds, or whose length of the time interval, depend on such a higher Sobolev norm of the data does not prove Theorem 2.10. There the unit time interval and the bounds ≲ ε must depend only on ε through the L2 curvature and second-fundamental-form hypotheses and the volume-radius lower bound r_vol(Σ0,1) ≥ 1/2.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1204.1767'
PDF_SHA256 = 'b152bd95477a37b032cb5e6e1f5f7a35b64f53e30bca15d28c6adc63f67e7d68'
EVIDENCE = [(12, 'to the case of a small initial data set'), (2, 'only on energy estimates and classical Sobolev inequalities')]

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import unicodedata
from urllib.request import Request, urlopen


def normalized(text):
    return "".join(ch.lower() for ch in unicodedata.normalize("NFKC", text) if ch.isalnum())


def verify(path):
    actual = sha256(path.read_bytes()).hexdigest()
    if actual != PDF_SHA256:
        raise ValueError("The PDF differs from the edition cited in the submission.")
    result = subprocess.run(["pdftotext", "-layout", str(path), "-"], capture_output=True, check=True)
    pages = result.stdout.decode("utf-8").split("\f")
    for page, anchor in EVIDENCE:
        if not 1 <= page <= len(pages) or normalized(anchor) not in normalized(pages[page-1]):
            raise ValueError(f"Source passage missing from PDF page {page}")
    print("Verified the PDF fingerprint and both page-specific source passages.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Check the cited passages using Poppler pdftotext.")
    parser.add_argument("pdf", nargs="?", type=Path, help="local copy of the cited PDF")
    args = parser.parse_args()
    if args.pdf:
        verify(args.pdf)
    else:
        request = Request(PDF_URL, headers={"User-Agent": "Scientific catalog source check/1.0"})
        with urlopen(request, timeout=45) as response, tempfile.TemporaryDirectory() as tmp:
            local = Path(tmp) / "source.pdf"
            local.write_bytes(response.read())
            verify(local)
