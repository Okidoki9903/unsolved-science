"""Open questions for operators related to rectangular Catalan combinatorics

Proved: the t = 1 inequalities (4.9)-(4.10) of Proposition 4. Open: the t = 1 + r versions (4.11)-(4.12) for all m, n and their combinatorial explanation, supported only by checks up to 8.

Following Question 9 (p. 14), for the symmetric functions e_{m,n}(x;q,t) and h_{m,n}(x;q,t) of rectangular Catalan combinatorics, set t = 1 + r. Prove that e_{m,n} - q^alpha e_{m-1,n} and (-qt)^{1-d} h_{m,n} - q^beta e_{m-1,n} are both e-positive for all m, n >= 1, as printed in (4.11)-(4.12). Here alpha, beta and d are the quantities fixed earlier in the paper; the excerpt does not define them. Success is a proof for all m, n together with a combinatorial explanation of the positivity.

An argument valid only at r = 0 is insufficient. That case is Proposition 4, already proved because one set of enumerated paths contains the other. The task is the lift to t = 1 + r, for which the author reports only that the statements were explicitly checked for all m, n <= 8.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1603.04476'
PDF_SHA256 = '49a21191f897f559b7e6802e3c255e876f53e5f7e376b56f454bad1e588183e1'
EVIDENCE = [(14, 'question of whether we have the stronger e-positivity property'), (14, 'we have inclusion between the sets of paths enumerated')]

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
