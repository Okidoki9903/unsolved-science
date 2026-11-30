"""The local Langlands conjecture for GSp(4)

The authors establish the dichotomy and the full local Langlands correspondence for GSp4 over characteristic-zero non-archimedean F. The excerpt poses no residual open question, and the proof depends on companion-paper results.

Reproduce Theorem 5.2: for F a non-archimedean local field of characteristic zero and π an irreducible smooth representation of GSp4(F), show that π has nonzero theta lift to exactly one of GSO(D) = GSO(4,0)(F), with D non-split, or GSO(V) = GSO(3,3)(F). Success requires both existence (at least one lift is nonzero) and exclusivity (never both), covering supercuspidal and non-supercuspidal π. This is a reproduction of a proved result, not an open question.

An argument that only specializes the Kudla–Rallis conservation relation of Theorem 5.1 is insufficient: equality m(π)+m#(π)=2n+2 is stated there only for supercuspidal π, while general irreducible π get only the inequality. The source closes the non-supercuspidal case using the explicit theta computations of the companion paper [GT4].

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/0706.0952'
PDF_SHA256 = 'f400aacae94bb92ed18ac70bc3faadfc9c027b0ba711a88dc24b67d46e4d7ac2'
EVIDENCE = [(12, 'one has the following two mutually exclusive possibilities'), (12, 'take into account the results of the companion paper')]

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
