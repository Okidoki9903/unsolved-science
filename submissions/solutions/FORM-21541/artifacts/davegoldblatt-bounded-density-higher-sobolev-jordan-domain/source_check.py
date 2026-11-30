"""Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations

Reported as known: bounded functions are dense when l = 1 on any open set, density fails for l > 1 on a non-Jordan planar domain, and Lewis proved density of smooth functions for l = 1 on Jordan domains. The Jordan-domain case with l > 1 is posed as open.

Let Ω ⊂ R² be a Jordan domain (∂Ω homeomorphic to ∂B1), and let L^{l,p}(Ω), l > 1, be the paper's Sobolev space. Decide Problem 5 (Section 3.5, PDF p.7): are the bounded functions in L^{l,p}(Ω) dense in L^{l,p}(Ω) for every Jordan domain Ω? A positive answer must prove density for every Jordan domain and for every l > 1 and p the problem allows. A result limited to some l or p, or to a subclass of Jordan domains, is partial progress and not a solution. A negative answer must give one explicit Jordan domain, specific l > 1 and p, and a function in L^{l,p}(Ω) that is not a limit, in the L^{l,p}(Ω) norm, of bounded functions in L^{l,p}(Ω).

The counterexample of [80] to density for l > 1 lives on a planar domain that is not Jordan, so re-deriving it does not answer the problem. The l = 1 statement, which the paper calls almost obvious for every open set, is also outside scope.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf'
PDF_SHA256 = '076a907442ec9f022c60d7094d5ac219034d0551a54f471e8830c9d1fa5988b9'
EVIDENCE = [(7, 'is not Jordan, which gives rise to the following'), (7, 'A direct extension of this property for')]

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
