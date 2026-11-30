"""An open question of Corteel, Lovejoy and Mallet

The authors establish a negative answer to the Corteel–Lovejoy–Mallet question (abstract); Theorem 1.2 is Gordon's classical result quoted as background. The excerpt states no residual open problem.

Reproduce Theorem 1.2 (page 3) in frequency notation, where f_i counts the parts equal to i. For integers k ≥ 2 and 1 ≤ a ≤ k and every n ≥ 0, the number of partitions of n with f_i + f_{i+1} < k for all i and f_1 < a equals the number with f_{(2k+1)j} = f_{(2k+1)j±a} = 0 for all j. Success is a proof valid for all such n, k, a, labelled as reproduction of a known theorem. The two-parameter series of the original question is not defined in the excerpt and is outside this task.

Take k = 2, a = 1, n = 1: the partition 1 satisfies f_i + f_{i+1} < 2 but is excluded by f_1 < 1, and the product side forbids parts congruent to 0 or ±1 mod 5, so both counts are 0. A version that drops f_1 < a gives 1 versus 0 and is rejected; at k = 2, a = 2 the statement must reduce to the first identity of Theorem 1.1.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://research.sabanciuniv.edu/33346/1/KKR_-_An_open_question_of_Corteel_Lovejoy_and_Mallet-rev4.pdf'
PDF_SHA256 = '57ae9c1d2e9c44127f11d1bc52c60292807f683598253dcc8318db5f7bad9971'
EVIDENCE = [(3, 'and integers k and a such that k'), (3, 'parts that are 1 or 4 modulo 5')]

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
