"""On De Giorgi's conjecture in dimension N≥9

The authors prove existence of the counterexample for N≥9. The excerpt does not settle the conjecture in dimensions N≤8 and poses no open question.

Reproduce Theorem 1.1 (PDF p. 3): for N≥9, exhibit a solution F of the minimal graph equation (1.6) that is not linear affine and, for every sufficiently small α>0, a bounded solution u_α of Δu+(1−u^2)u=0 in R^N with u_α(0)=0 and ∂_{y_N}u_α>0 everywhere, modelled on the dilated graph Γ_α=α^{-1}Γ. Success requires monotonicity at every point and uses the asymptotic control of F from Theorem 3.1 (PDF p. 16). The remaining conclusions of Theorem 1.1 are truncated in the excerpt and must be read from the paper.

The split is by dimension. Per the abstract, De Giorgi's conjecture asserts hyperplanar level sets 'at least for dimension N≤8', and the counterexample is built on the minimal graph that is not a hyperplane, found by Bombieri, De Giorgi and Giusti in R^N for N≥9. A valid submission must take N≥9 and a non-affine solution F of (1.6). A construction that uses an affine F, or that claims a conclusion for N≤8, is outside Theorem 1.1.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/0806.3141'
PDF_SHA256 = 'fea6bdf619ef059055cc83ac4989bf4547d970433cf47520cf46f3a44cdfbbfd'
EVIDENCE = [(3, 'a linear affine function, such that for all'), (16, 'asymptotic behavior of the minimal graph')]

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
