"""UNSOLVED PROBLEMS IN BCK-ALGEBRAS

Established per the survey: Traczyk showed each V_n is a variety, that the chain V_1⊂V_2⊂… is strictly increasing, and that V_1 is the variety of commutative BCK-algebras. The paper also records, without attribution in the excerpt, that V_2 is determined by Cornish's condition. Open (as of 2001): whether x_n = y_n axiomatizes V_n for general n.

Use the operation x∧y = x*(x*y) and the BCK-sequences x_0=x, y_0=y, x_1=y∧x, y_1=x∧y, x_k = x_{k-2}∧x_{k-1}, y_k = y_{k-2}∧y_{k-1} (pages 4 and 9). Let V_n be Traczyk's variety of BCK-algebras satisfying x_n = x_{n+1} on all BCK-chains. Settle Problem 5 (page 9) in one of two ways: prove that for every n ≥ 1 the class defined by the two-variable identity x_n = y_n equals V_n, or give a specific n and a BCK-algebra lying in exactly one of the two classes.

Checking only n=1 and n=2 does not count. The paper already records that V_1 (commutative algebras) is defined by y∧x = x∧y, i.e. x_1=y_1, and that V_2 is defined by Cornish's condition x∧(y∧x) = y∧(x∧y), i.e. x_2=y_2, so these cases reproduce known results.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.koreascience.or.kr:443/article/JAKO200110736856824.pdf'
PDF_SHA256 = '86772600e3890cb860fc1e0584bd11c3509226a23bb6a26f9885edfb52faeffb'
EVIDENCE = [(9, 'Prove or disprove that the variety Vn'), (9, "which is known in the literature as the Cornish's condition")]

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
