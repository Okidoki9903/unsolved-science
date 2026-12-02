"""Proof of the main conjecture in Vinogradov's Mean Value Theorem \break for degrees higher than three

The authors prove Theorem 4.1 and deduce the Vinogradov bound (Theorem 1.1) with an N^ε loss, noting the loss is removable for p>n(n+1). The excerpt poses no open question.

Reproduce Theorem 4.1 (PDF p. 4): for points t_i in ((i−1)/N, i/N], 1≤i≤N, every R≳N^n, every ball B_R in R^n, complex a_i and p≥2, bound the w_{B_R}-weighted, |B_R|-normalised L^p norm of Σ a_i e(x_1 t_i+…+x_n t_i^n) by (N^ε + N^{(1/2)(1−n(n+1)/p)+ε}) times the l^2 norm of (a_i). Success means deriving this from the decoupling inequality Theorem 1.2 with an implicit constant independent of N, R and the a_i.

An argument handling only a_i=1 is insufficient. That special case is what feeds Corollary 4.2 and the solution count, but Theorem 4.1 demands a constant uniform over all complex coefficient vectors, measured by their l^2 norm.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1512.01565'
PDF_SHA256 = '5a6b7f66580d3f7db123f4e715aed5ef373cb0c96ee28b226be823cb68759abe'
EVIDENCE = [(4, 'discrete restriction estimate which follows quite easily'), (4, 'the implicit constant does not depend on N')]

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
