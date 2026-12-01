"""On an open problem of Green and Losonczy: exact enumeration of freely braided permutations

The author proves the exact generating function, closing the enumeration problem posed by Green and Losonczy. The excerpt identifies no residual open question.

Reproduce Theorem 1.3 (proved in Section 2 of the paper): with f_n the number of freely braided permutations in S_n, show that the generating function of f_n is (1-3x-2x^2+(1+x)sqrt(1-4x)) / (1-4x-x^2+(1-x^2)sqrt(1-4x)), whose expansion begins 1 + x + 2x^2 + 6x^3 + 20x^4 + 71x^5. Page 2 of the excerpt relates the count to pattern classes via #S_n(1234,1243,1324,2134) = #S_n(4321,4231,4312,3421). The paper's route uses the recurrences for A_m(n) and B_1(n) in Proposition 2.3 and Theorems 2.4, 2.5 and 2.7. Success is a full derivation or a machine-checked proof of this first closed form. The second displayed expression of Theorem 1.3, written with the Catalan generating function C(x), is not a target as transcribed in the excerpt and must be checked against the published paper before use.

Expanding the first closed form gives 1 + x + 2x^2 + 6x^3 + 20x^4 + 71x^5. The x^4 coefficient 20 = 24 - 4 is what excluding four distinct length-4 patterns forces, whereas excluding a single length-4 pattern would leave 23. The second expression as it appears in the excerpt, (1-3x-x^2+x^3-x^2(1+x)^2 C(x)) / (1-4x-x^2), expands to 1 + x + 3x^2 + ..., which exceeds 2! = 2 at n = 2. It is therefore not equal to the first form as transcribed, and a submission that matches it instead of the first form is rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://dmtcs.episciences.org/327/pdf'
PDF_SHA256 = '65ad0957561d11adda50ee6d8a01110814a1adec6e8296a936bdc2b796bd1d83'
EVIDENCE = [(2, 'a complete answer for the number of freely-braided permutations'), (2, 'The generating function for the number of freely-braided permutations')]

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
