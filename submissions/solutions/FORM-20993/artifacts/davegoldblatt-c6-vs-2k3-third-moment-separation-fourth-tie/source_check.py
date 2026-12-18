"""Spectral Moment Invariants and the Weisfeiler–Leman Hierarchy: Separating Power, a Fundamental Limitation, and Three Open Problems

The author proves p*(C6, 2K3) = 3 and notes the fourth-moment tie. The open problems on page 5 (pattern size for homomorphism densities, canonical Laplacian eigenvector encodings, asymptotics for strongly regular parameter tuples) are posed, not solved, and cannot be scoped from this excerpt.

Reproduce Proposition 3.1 and Remark 3.2 (page 2). For the 6-cycle C6 and the disjoint union 2K3 of two triangles, with m_k the trace of the k-th power of the adjacency matrix and Sigma_p = (m_1,...,m_p), show that m_1 and m_2 agree, m_3 differs (0 versus 12), and m_4 agrees (36 for both). Conclude that the separation order p*(C6, 2K3) of Definition 2.10 equals 3. Success is the explicit eigenvalue or closed-walk computation for both graphs.

The claim that Sigma_4 fails to separate the pair must be rejected. By Definition 2.3 Sigma_4 contains m_3, so it separates C6 from 2K3 even though m_4 by itself ties. The abstract's phrase that the pair is not separated by Sigma_4 holds only for the single moment m_4, which is how Remark 3.2 states it.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.americaspg.com/article/4462/pdf/stream'
PDF_SHA256 = '6942cd0b9e4705c3dc9d29abfdc1328e5a67bfa01a9ddbe38d561923b0252029'
EVIDENCE = [(2, 'the fourth moment ties again after the third moment'), (2, 'any two 2-regular graphs on 6 vertices are')]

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
