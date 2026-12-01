"""On two long standing open problems on $L_p$-spaces

The survey records partial results by others (for example, Lindenstrauss–Pełczyński: an infinite dimensional complemented subspace of L1 with an unconditional basis is isomorphic to ℓ1) and Rosenthal's operator-level counterexample. Problem 2 for projections is presented as open and is credited to [45], [14] and [7], not to Popov.

Following Problem 2 on PDF page 4: decide whether every complemented subspace of L1 without the Schur property is isomorphic to L1. Equivalently, decide whether every non-Dunford-Pettis bounded linear projection P on L1 is an Enflo operator. Success is a proof valid for all such projections, or one explicit projection on L1 that is not Dunford-Pettis and whose range is not isomorphic to L1. By the stated implication, such a projection would also answer Problem 1 negatively.

Rosenthal's biased coin convolution operator on L1 is non-Dunford-Pettis and not an Enflo operator, yet it does not answer Problem 2 because it is only a bounded operator, not a projection. A valid counterexample must be idempotent, which is the difficulty the survey singles out.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://journals.pnu.edu.ua/index.php/cmp/article/download/3907/4480'
PDF_SHA256 = '3459546f651b9d26dad813fa151adb306a120563598054e99b3de38d0c8e8efa'
EVIDENCE = [(4, 'whether each non-Schur complemented subspace of L1 is isomorphic'), (4, 'biased coin convolution operator')]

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
