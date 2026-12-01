"""Open questions in descriptive set theory and dynamical systems

Established (Kaya): pointed Cantor minimal conjugacy is Borel and bireducible with =+. Open per the authors: Borelness for all (unpointed) Cantor minimal systems.

Address Question 1.6. Decide whether topological conjugacy, viewed as an equivalence relation on the space of all Cantor minimal systems (in the standard Borel parametrization the authors intend, which the excerpt does not spell out), is a Borel equivalence relation. Success is a proof of Borelness or a proof that the relation is not Borel, for unpointed systems.

A proof that conjugacy of pointed Cantor minimal systems is Borel, or bireducible with =+, only reproduces Kaya's theorem [27] and does not count. A conjugacy between unpointed systems need not respect any chosen base point, and that is exactly the case the paper flags as unknown.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2305.00248'
PDF_SHA256 = '62e5c2e5c3ccf1466913e671243999e7acb6d2a827761a70f5183cd07e278f14'
EVIDENCE = [(3, 'Is the topological conjugacy relation for all Cantor'), (3, 'But the answer to the above general problem seems')]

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
