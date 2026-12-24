"""Known Results and Open Problems on C1 linearization in Banach Spaces

The authors proved C^1 linearization under the non-resonance condition (2) (Theorem 3), and they state that their counterexamples have an infinite-dimensional Jordan block. Whether that block is necessary, whether counterexamples with a selfadjoint linear part exist, and, if not, whether (2) can be improved for selfadjoint or even normal A, are posed as open questions. Nothing is conjectured.

Work in the setting of Theorem 3 (page 3): maps T x = A x + X(x) near 0 with A and A^{-1} bounded, A a contraction, and X of class C^{1,1} with X(0) = 0 and DX(0) = 0. Following Problem 2 (page 7), either construct such a T with A selfadjoint that admits no local C^1 conjugacy R x = x + φ(x) with R T R^{-1} = A, or, if no such counterexample is possible, prove that for selfadjoint (or even normal) A the non-resonance condition (2) of Theorem 3 can be improved, that is, replaced by a less restrictive condition under which C^1 linearization still holds. A counterexample must show non-existence of any C^1 conjugacy, not merely failure of one construction.

Sternberg's two-dimensional contraction, which cannot be linearized in class C^2, does not qualify. The question concerns C^1 conjugacy, and Hartman's Theorem 1 (page 2) gives C^1 linearization for every finite-dimensional contraction with C^{1,1} nonlinearity, so any valid counterexample must be infinite-dimensional.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'http://www.journals.usp.br/spjournal/article/download/74496/78111'
PDF_SHA256 = 'b07a9bc9135354325d144e91d9a785c74cc66ca36d45d8f22a2c56d77d246714'
EVIDENCE = [(7, 'Can one have counterexamples with a selfadjoint linear part'), (2, 'contraction in two dimensions that cannot be linearized')]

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
