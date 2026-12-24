"""A short tour of operator learning theory: Convergence rates, statistical limits, and open questions

Established: the polylogarithmic lower bound over C^k balls (Theorem 3). Left open (Figure 1, Section 4): whether ERM is minimax optimal beyond holomorphy, and fast rates for fully trainable networks.

Reproduce Theorem 3 (p. 8). Let rho be a Gaussian measure on U whose covariance eigenvalues satisfy inf_j j^(2 theta) lambda_j > 0 for some theta > 1/2, fix k in N, and let V be a Hilbert function space containing constant functions. Show there is c = c(k, theta) > 0 such that, for all n, the nonlinear sampling n-width in L^2_rho(U;V) of the set of C^k operators with C^k norm at most 1 is at least c(1+log n)^(-k(theta+3)). Success includes the paper's reduction: a C^k functional is identified with an operator taking constant-function values, so the functional lower bound transfers to operators.

Under Theorem 3's hypotheses (Gaussian input measure with inf_j j^(2 theta) lambda_j(Cov(rho)) > 0 for some theta > 1/2, and V a Hilbert function space containing constant functions), any claimed method with worst-case L^2_rho(U;V) error at most C n^(-alpha), alpha > 0, uniformly over the whole C^k unit ball contradicts the bound and must be rejected, however large k is ('no method can exhibit algebraic sample complexity uniformly over K', p. 8). Algebraic ERM upper bounds for holomorphic operators (Theorem 1, Section 2) are not a countercase. They assume a holomorphic extension of the operator and an input measure supported in E_inf^{-1}(H_{r,R}), not the C^k unit ball under a Gaussian measure.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2603.00819'
PDF_SHA256 = '69547e775ffdf3f24010e4395c0833315ec25127524e23229f04fa578357ed62'
EVIDENCE = [(8, 'method can exhibit algebraic sample complexity uniformly over'), (8, 'containing constant functions, then there exists')]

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
