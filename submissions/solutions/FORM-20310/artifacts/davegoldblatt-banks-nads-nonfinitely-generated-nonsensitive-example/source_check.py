"""Answering two open problems on Banks theorem for non-autonomous dynamical systems

The authors establish existence of both examples, settling the two questions positively. Nothing in the excerpt is left open; this is a reproduction task.

Reproduce Example 7: starting from the almost equicontinuous, non-minimal homeomorphism (X,f) of [1, Theorem 4.2], define f_{4n-3}=f_{4n}=f^n and f_{4n-2}=f_{4n-1}=f^{-n}. Verify that the resulting non-autonomous system is not finitely generated, is topologically transitive, has dense periodic points in the sense of Definition 2, has two invariant periodic points with disjoint orbits, and is not sensitive. Success is a complete check of each listed property; note that each block of four maps composes to the identity, so every point is periodic.

Theorem 4 ([8, Theorem 3.1]) concludes sensitivity for a NADS that meets all of its conditions, and Open Problem 5 singles out finite generation as one of those conditions. Example 7, built from the maps f^n and f^{-n} for all n, is stated by the paper to be not finitely generated; it keeps the other conditions of Theorem 4 and fails to be sensitive (Remark 8). A finitely generated system satisfying the remaining conditions is sensitive by Theorem 4 and therefore cannot serve as the counterexample. The finitely generated but non-periodic case is the separate Open Problem 6, answered by Example 9, and does not substitute for Example 7.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1910.00934'
PDF_SHA256 = '3cae12e15e69706926fe2a590726dea558ea4dc33ea1eb2c7ccdf79e61232ed9'
EVIDENCE = [(3, 'a positive answer to Open Problem 5'), (2, 'Fix an almost equicontinuous and non-minimal homeomorphism')]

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
