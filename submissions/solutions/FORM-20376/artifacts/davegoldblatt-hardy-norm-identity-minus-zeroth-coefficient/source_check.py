"""Bounded compact and dual compact approximation properties of Hardy spaces: New results and open problems

For this operator the authors prove nothing new and only quote known facts: the L^p norm is C_p (their ref. [11]), the H^infinity norm is 2 (formula (5.3), ref. [10]), and strict inequality holds for sufficiently small p ≥ 1. They report that the exact H^p value 'does not seem to be known' for p in [1,infinity) minus {2}; the general case of K_n and P_r is posed as Open problem 5.2.

Following the n = 0 case of Open problem 5.2 (page 14), let K_0 f = f^(0), the zeroth Fourier coefficient, so (I - K_0)f = f - f^(0) on the classical Hardy space H^p of the unit circle. Determine the exact operator norm of I - K_0 on H^p as a function of p, for every p in [1,infinity) except p = 2. Success is an exact value with matching upper and lower bounds; a one-sided estimate is only partial progress.

A claimed answer 'the H^p norm equals the L^p norm C_p for every p' fails near p = 1: page 14 records that C_p tends to 2 as p tends to 1, while the H^p norm stays below 1.7047 for sufficiently small p ≥ 1. The excerpt does not say whether the two norms differ for other p.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2308.04072'
PDF_SHA256 = '3cc555fa5995dc3ab80018a9a9ff06566828eb200e10d5b0a6f684b663f01f66'
EVIDENCE = [(14, 'does not seem to be'), (14, 'for sufficiently small p')]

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
