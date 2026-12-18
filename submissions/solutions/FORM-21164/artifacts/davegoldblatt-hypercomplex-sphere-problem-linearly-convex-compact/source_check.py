"""Known Results and Open Problems in Hypercomplex Convexity

The survey proves none of this: Problems 1a and 2 are listed as open, alongside the cited result that all H-convex compacts are linearly convex (Theorem 1). The C² version (Problem 1, sphere S²) is also stated as open.

Following Problem 1a (PDF page 6): decide whether there exists a linearly convex compact set K in the hypercomplex space H² whose cohomology groups all coincide with the corresponding cohomology groups of some sphere S^m with 4 ≤ m ≤ 6. Success is either an explicit K with verified linear convexity and a full computation of its cohomology in every degree, or a proof that no such K exists for any m in {4, 5, 6}. The excerpt does not reproduce the definition of linear convexity in H² or name the cohomology theory used, so both must be taken from the paper itself.

A compact K with nonzero cohomology in degree m but also in some degree i with 1 ≤ i < m is rejected, since all groups must agree with those of S^m. Conversely, a valid example with m ≥ 4 would have H^m(K) ≠ 0 and no nonzero group in degrees 1..m−1, answering Problem 2 negatively for n = 2.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://sciendo.com/pdf/10.2478/auom-2014-0025'
PDF_SHA256 = '3330d275489d7c2785ce71af2d9f3bc4181bf9b47e75b0ee98a4d0472b5db17e'
EVIDENCE = [(6, 'the corresponding cohomology group of some sphere'), (6, 'Is this true that there exists i')]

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
