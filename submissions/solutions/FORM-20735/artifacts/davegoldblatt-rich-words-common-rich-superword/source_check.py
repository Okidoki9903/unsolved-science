"""Conferences WORDS, years 1997-2017: Open Problems and Conjectures

The survey lists this as an open question from a WORDS presentation on palindromic defect. The excerpt records no progress on it: the nearby 'Advances in problems solving' paragraph covers only Conjecture 2.4.17.5, which it reports true for marked morphisms. A companion question, counting rich words of a given length (2.4.17.2), is separate and should not be merged into this one.

Input: two finite rich words u and v over a finite alphabet. A word of length n is rich when it has n+1 distinct palindromic factors, counting the empty word. Task (Question 2.4.17.3): give an algorithm that decides whether some rich word w contains both u and v as factors, or prove that no such algorithm exists. Success is a proven-correct decision procedure or an undecidability proof.

Richness is not closed under concatenation, so a procedure that only tests whether the concatenation uv is rich is wrong. For u = ab and v = ca (both rich), uv = abca has only 4 distinct palindromic factors (ε, a, b, c) at length 4, so it is not rich. Yet vu = caab (palindromic factors ε, a, b, c, aa) and cab (ε, a, b, c) are rich and contain both u and v as factors. The correct answer for this pair is therefore 'yes'.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://hal.science/hal-01788762/document'
PDF_SHA256 = '27b24392d23750f9ef20fc99632824d05be996215c21e9a17b8d08b238c644f1'
EVIDENCE = [(16, 'decide whether two rich words are factors of a common'), (16, 'Words with zero palindromic defect are usually called rich words')]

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
