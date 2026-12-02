"""Proofs Without Nominals: Gödel's Ontological Argument, its Shallow Embedding, and the Open Questions of the Monatshefte Notes

The author proves Theorem 6 and reports Questions 1-3 of the Notes as answered. The excerpt shows no residual open question, so the task is independent reproduction of a proved result.

Reproduce Theorem 6(a)-(b) (PDF p.9) for variant 2 and for Scott's variant with Ax1Gen, with no condition on the accessibility relation. First derive that an actual God-like being exists at every world (Theorem 4, from Ax1Gen, Ax2a and Ax4; Theorem 5 uses A1 and A2 instead). Then derive Th3 (possible existence implies necessary existence), Th5/T3, and the collapse 'phi implies necessarily phi' for every phi, using additionally only Th1 (resp. T2). Success is a derivation in which every substituted term lies in the modal object language, with no nominal or satisfaction operator.

Part (c), OneWorld (if w accesses v then v = w), must be excluded from the hybrid-free claim. Its proof applies the collapse to the nominal 'lambda u. u = w', so it is a statement about the embedding's models, and a submission certifying (c) as nominal-free is rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2609.36279'
PDF_SHA256 = 'ceea87f480693db536f6dc8a72daee69f8216a4fe1b585dcda1a7f648d38855e'
EVIDENCE = [(9, 'its proof instantiating the collapse at a nominal'), (8, 'uses Ax1Gen, Ax2a and Ax4, with no frame condition')]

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
