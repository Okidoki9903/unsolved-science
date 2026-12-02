"""Local models of Shimura varieties and a conjecture of Kottwitz

Proved: structure of M^loc (Thm 0.1), the PEL integral model (Thm 0.2), Kottwitz centrality (Thm 0.3). Conjectured: a local model diagram for general Shimura varieties; abelian type is deferred to joint work.

Take a Shimura variety with local data (G, K, {μ}), where G splits over a tamely ramified extension of Q_p and K is parahoric. Construct an integral model over the ring of integers of the local reflex field that admits a local model diagram, so that it is étale-locally isomorphic to the Pappas–Zhu local model M^loc for (G, K, {μ}) (conjecture after Theorem 0.2, p.3). Success means producing such a model for general Shimura data of this kind, not only for the PEL data covered by Theorem 0.2 or for isolated additional cases.

A submission that treats only PEL data with G connected, tamely ramified, and a parahoric lattice-chain stabilizer merely reproduces Theorem 0.2. One that proves centrality of the semisimple Frobenius trace reproduces Theorem 0.3; neither addresses the conjecture.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1110.5588'
PDF_SHA256 = 'cbb879126ff50a5431e06046edd55d1da3ee4d260ddd4d80202a043e21b18b27'
EVIDENCE = [(3, 'has an integral model which affords'), (3, 'in addition, that G is connected')]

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
