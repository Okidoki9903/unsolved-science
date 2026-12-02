"""An open problem on Jeśmanowicz' conjecture concerning primitive Pythagorean triples

Established: Jeśmanowicz's conjecture for every primitive triple with n = 31 (Theorem 1.1). Still open, per the introduction: the general conjecture for arbitrary primitive Pythagorean triples.

Reproduce Theorem 1.1 (page 2): for every even m > 31 with gcd(m,31) = 1, show that (m² − 31²)^x + (62m)^y = (m² + 31²)^z has (2,2,2) as its only solution in positive integers. Success is a complete proof (for example, a machine-checked one) covering every such m. The residual open question is Jeśmanowicz's conjecture for general primitive triples, which this paper does not address.

Odd m (for example m = 33) lies outside the scope, because mn is then odd and (m² − n², 2mn, m² + n²) is not a primitive triple of the required form. A proof that handles only m with 3 ∤ m is insufficient, since Lemma 3.2 shows a counterexample would need 3 | m.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.3336/gm.54.2.02'
PDF_SHA256 = 'd716dedd526a3fefd14820ab6405e67e075adfa7845386f985bfe4115bfadfbf'
EVIDENCE = [(2, 'Prove Jeśmanowicz’ conjecture for n = 31'), (2, 'Let m > 31 be an even integer with gcd(m, 31)')]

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
