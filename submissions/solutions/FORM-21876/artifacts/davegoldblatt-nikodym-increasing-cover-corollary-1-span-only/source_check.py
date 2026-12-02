"""A Survey on Valdivia Open Question on Nikodým Sets

The authors prove Corollary 1 as a special case of Proposition 2. It does not establish the strong-Nikodým property (some B_m being Nikodým), and the precise statement of Valdivia's question is not in the excerpt.

Reproduce Corollary 1 (PDF p.3). Let A be an algebra of subsets of a set Omega, B a subset of A that is a Nikodým set for ba(A) (every countable B-pointwise bounded subset of ba(A) is norm bounded), and {B_n} an increasing covering of B. Show there is an m such that the closure in L(A) of the absolutely convex hull of {m e_B : B in B_m} contains {e_A : A in A}, which gives condition 1 of Proposition 1 for B_m. Success is a proof valid for every increasing covering, via Proposition 2 and the Baire category argument, with m allowed to depend on the covering.

Concluding that B_m is itself a Nikodým set is rejected. Corollary 1 gives only condition 1 of Proposition 1 for B_m, not condition 2 (B_m-pointwise bounded subsets of L(A)* are bounded), and Proposition 3 is stated precisely for sets that satisfy condition 1 yet are not Nikodým.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://riunet.upv.es/bitstream/10251/194479/1/LopezLopezMoll%20-%20A%20Survey%20on%20Valdivia%20Open%20Question%20on%20Nikodym%20Sets.pdf'
PDF_SHA256 = '3607f7f7da801c8eb3ffb223d05e781f46e881f4f64a2eac527570bacb26db35'
EVIDENCE = [(3, 'closure in L(A) of the absolutely convex hull of'), (2, 'if and only if the following two conditions hold')]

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
