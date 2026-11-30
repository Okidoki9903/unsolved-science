"""Open Problems for 2006 Hanoi Conference Proceedings

Per the source: stable tameness is proved for elements of length at most 3 over any UFD (Edo, J. Algebra 287 (2005) 15-31), and the length-4 case is reported as resolved by Sooraj Kuttykrishnan under a further mild condition on R, with no reference given. Problem 1 in general remains open in the source. Problem 2 (understanding the factor W in Af_2(k) *_{Bf_2(k)} W) is separate, and the amalgamated-free-product structure itself is cited as already proved in [2], [3].

Let R = k[x_1,...,x_n] for a field k. Let GA_2(R) be the R-automorphisms of the affine plane over R, and call an element stably tame if it becomes tame after adjoining extra variables. The length of an element is the minimal number of elementary automorphisms in a factorization of it in GA_2(K), K the field of fractions of R. Decide Wright's Problem 1 (p. 1): either prove that every element of GA_2(R) is stably tame, or exhibit an element that is not. By the results cited in the remark, a counterexample must have length at least 4, and at least 5 if R satisfies the further mild condition required by Kuttykrishnan's length-4 result.

A proof covering only elements of length at most 3 over a UFD reproduces Edo's theorem [1], and a length-4 proof over a UFD that also satisfies Kuttykrishnan's further mild condition reproduces his reported result; neither counts as progress, and a candidate counterexample of length at most 3 over k[x_1,...,x_n] is already ruled out. By contrast, establishing the length-4 case for every UFD, without that extra condition, is not covered by the remark and would be new.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.math.ru.nl/~maubach/Hanoi/Wright.pdf'
PDF_SHA256 = '4e6886f05b057c8a17c7863d1a20637e95fac9dd8b686694ea3871001109b9fc'
EVIDENCE = [(1, 'This question is answered affirmatively for elements of length'), (1, 'These results assume only that R be a UFD')]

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
