"""Bias of group generators in finite and profinite groups: known results and open problems

Established: β_t(G) is eventually decreasing and tends to 0 (Proposition 1), and β_t(G) ≥ β_t(G/N) for t ≥ d(G) (Proposition 3). Open: monotonicity for all t ≥ d(G) (Question 1).

For a finite group G, let Q_{G,t} be the distribution of the first entry of a uniformly random generating t-tuple of G, defined for t ≥ d(G). Let β_t(G) be the total variation distance between Q_{G,t} and the uniform distribution on G. Task (Question 1): prove that β_{t1}(G) ≤ β_{t2}(G) whenever t1 ≥ t2 ≥ d(G) for every finite G, or exhibit a finite G and a pair t1 > t2 where it fails.

Proposition 1's eventual monotonicity does not answer the question. A proof that the ratio σ_{G,t}(g) is monotone in t for each fixed g also fails, because the survey exhibits g with σ_{G,3}(g) < σ_{G,4}(g) > σ_{G,5}(g).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://ijgt.ui.ac.ir/article_9895_88e6083ca4021d45413514f530fff685.pdf'
PDF_SHA256 = '6cbaa7e5e08fd12caaa1972ad3d32b0c203d734ba41de33e7c6a722b866a7c6f'
EVIDENCE = [(5, 'Is it true that βt1 (G) ≤ βt2 (G) whenever'), (4, 'is a monotonically decreasing function when t is large enough')]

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
