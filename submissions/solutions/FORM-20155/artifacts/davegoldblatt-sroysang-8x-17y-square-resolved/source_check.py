"""ON AN OPEN PROBLEM BY B. SROYSANG

Established: the complete solution set (Theorem 2.1). Its proof uses Catalan's conjecture, stated as Proposition 2.1. Nothing remains open for this equation. The only remaining task is to check the proof, including the cases not shown in the excerpt.

Over non-negative integers (x, y, z), show that 8^x + 17^y = z^2 holds exactly for (x, y, z) in {(1,0,3), (1,1,5), (2,1,9), (3,1,23)}, reproducing Theorem 2.1. Success means a complete proof that covers every case: x=0 (17^y + 1 is never a square), y=0 (only x=1, z=3), y=1 (Lemma 2.1: 8^x + 17 = z^2 only for x = 1, 2, 3), and all remaining (x, y), whose treatment is not shown in the excerpt. This checks a published result; it is not a new open problem.

An answer giving only (1,0,3) is rejected. That is the unique solution Sroysang found for the companion equation 8^x + 19^y = z^2, but here 8 + 17 = 25, 64 + 17 = 81 and 512 + 17 = 529 are all squares, which gives (1,1,5), (2,1,9) and (3,1,23). An answer listing any solution outside these four is also rejected, because Theorem 2.1 states they are the only ones.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://dergipark.org.tr/en/download/article-file/275620'
PDF_SHA256 = '5e6362e26d110b0360f593d102d438051a1fd462febd27b5a92013b53416293b'
EVIDENCE = [(1, 'the set of all solutions (x, y, z) for the Diophantine equation'), (2, 'The only solutions to the Diophantine equation 8x + 17y')]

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
