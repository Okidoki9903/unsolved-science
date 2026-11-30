"""A proof of Demailly's strong openness conjecture

The authors fully prove the conjecture, and its applications appear in Section 3. The excerpt identifies no remaining open part.

Reproduce Theorem 1.1. Let phi be a negative plurisubharmonic function on the unit polydisc Delta^n in C^n, and let F be holomorphic on Delta^n with the integral of |F|^2 e^{-phi} with respect to Lebesgue measure finite. Show that for some r in (0,1) there is p > 1 such that |F|^2 e^{-p phi} is integrable on the polydisc of radius r. Success is a complete proof of this local statement. Consequences such as Corollaries 3.1 and 3.2 are outside the target.

Taking p = 1 is exactly the hypothesis that |F|^2 e^{-phi} is integrable, so it proves nothing. The content of Theorem 1.1 is a strict exponent gain, some p > 1. An argument that only recovers integrability at p = 1, even on a smaller polydisc, does not establish the theorem. The gain is also asserted only locally, on the polydisc Delta^n_r for some r in (0,1). A target demanding integrability of |F|^2 e^{-p phi} for some p > 1 on the whole unit polydisc Delta^n asserts more than Theorem 1.1, and the excerpt gives no support for that stronger version.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'http://annals.math.princeton.edu/wp-content/uploads/annals-v182-n2-p05-p.pdf'
PDF_SHA256 = 'f1b155ff1615d60eaeb3d2c7347f301efd6a869aa0eddd2ae3da59b361919b28'
EVIDENCE = [(2, 'be a negative plurisubharmonic function on the unit polydisc'), (2, 'the truth of the strong openness conjecture is equivalent')]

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
