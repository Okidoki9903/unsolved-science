"""A Short Note on some open problems in the geometry of operator ideals

Established: right-accessible implies A-LRP (Proposition 1.4), and Pisier's ideal is not right-accessible. Open: the converse implication, and whether Pisier's ideal satisfies its own LRP.

Let (A, A) be a maximal Banach ideal. Right-accessibility is as in Definition 1.3(i): every operator T from a finite dimensional E into Y factors through a finite dimensional subspace N of Y with ideal norm at most (1+ε)A(T). The A-LRP is as in Definition 1.1. Resolve the open half of Problem 1.5 (packet page 3): prove that the A-LRP implies right-accessibility for every maximal Banach ideal, or construct a maximal Banach ideal that satisfies the A-LRP and is not right-accessible. Success is a proof of that implication or one such explicit ideal.

Pisier's ideal (A_P, A_P) is maximal and not right-accessible, so it is the natural test case (Problem 1.6). If it satisfies the A_P-LRP, the equivalence in Problem 1.5 fails. If it does not, this ideal does not refute the equivalence, but Problem 1.2 is answered negatively. A proof that right-accessible maximal Banach ideals satisfy the A-LRP only re-derives Proposition 1.4 and is rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/0711.4132'
PDF_SHA256 = 'bdf42d061559e0f8aa4574f01d8c984cd64e96b7e1fdb0dfaf64832f433e3ddc'
EVIDENCE = [(3, 'Are then the following'), (2, 'Pisier constructed explicitly a maximal Banach ideal')]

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
