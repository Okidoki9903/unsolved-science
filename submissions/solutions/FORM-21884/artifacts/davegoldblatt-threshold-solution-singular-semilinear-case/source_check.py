"""Elliptic Problems with Non Lipschitz Nonlinearities: Some Recent Results and Open Questions

Established: Theorem 4 gives no positive solution for lambda < Lambda_1, and for lambda > Lambda_1 a positive solution plus a further nonzero nonnegative solution. For r in (1,2), Theorem 3(ii) gives a nonzero nonnegative solution at its threshold Lambda_1; it does not assert a positive one there. Open, as stated after Theorem 4: whether a nonzero nonnegative (or positive) solution exists at lambda = Lambda_1 for r in (0,1], s in (1,2).

Let Omega be a bounded smooth domain in R^N, p = 2, r in (0,1], s in (1,2), and let Lambda_1 be the constant of Theorem 4. Decide whether -Laplacian(u) = (lambda|u|^{s-2}u - |u|^{r-2}u) * chi_{u != 0} in Omega, with u = 0 on the boundary, has a nonzero nonnegative solution when lambda = Lambda_1, and if so whether a positive one exists. Success is an existence proof or a nonexistence proof at exactly lambda = Lambda_1 for this parameter range.

Theorem 3(ii) gives a nonzero nonnegative solution at lambda = Lambda_1 only for r in (1,2), so quoting it does not cover r in (0,1]. A limit of the solutions u_lambda as lambda decreases to Lambda_1 counts only if it is shown to be nonzero, since the zero function trivially satisfies the equation.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://journalmta.com/index.php/jmta/article/download/5/3'
PDF_SHA256 = '625799744b1005465a7c12965fd7e917f61d58c0a3928ff95b6c310bc53780b1'
EVIDENCE = [(5, 'about the existence of nonzero and nonnegative solutions'), (4, 'at least a nonzero and nonnegative solution')]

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
