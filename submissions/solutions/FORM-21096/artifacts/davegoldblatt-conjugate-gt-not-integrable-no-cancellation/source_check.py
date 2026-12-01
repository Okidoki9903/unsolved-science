"""The Feynman integral path a Henstock integral: a survey and open problems

The source asserts non-integrability of g*·g^T as a worked example resting on Theorem 5.1; it is not an open problem. The survey's actual open problems are not in the excerpt and are not restated here.

Verify Example 5.1 (PDF p. 9) as a reproduction task. Take g^T and G^T as in the source's expressions (5.1)–(5.2), which the excerpt does not reproduce, with integration in the Henstock (Riemann-sum) sense on R^T. Show that for f = g*, the complex conjugate of g^T, the Riemann sums of f·g^T·|I[N]| = |g^T|^2·|I[N]| diverge. Then conclude from the equivalence in Theorem 5.1 that g* is not G^T-integrable.

Contrast f = 1 with f = g* in Theorem 5.1. For f = 1, G^T is integrable on R^T by [7, Theorem 168] (PDF p. 8), so g^T·|I| is integrable too. For f = g*, the product g*·g^T = |g^T|^2 is always positive, so no cancellation occurs in the Riemann sums; the source asserts they diverge, hence g* is not G^T-integrable.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2002.12691'
PDF_SHA256 = '93f78dcf3107e92008a608d7803a6512c236ddd6fae281ff06e0367f5600e4ba'
EVIDENCE = [(9, 'no cancellation takes place when Riemann sums are formed'), (8, 'and defines a distribution function')]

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
