"""On an open problem of Gui, Xu and Wang

The authors prove a sufficient condition on the levels l_j. The excerpt does not address whether the constant 2/9 is sharp. The displayed inequality is broken in the extraction and is read here as sum 1/(l_j+1) < 2/9; the definition of the truncated sharing sets is not in the excerpt.

Prove Theorem 2.7 (page 3). Let Omega be the complex plane minus k distinct points, f and g transcendental or admissible meromorphic functions in Omega, and alpha_1..alpha_5 distinct small functions of both. Let l_1..l_5 be positive integers or +infinity with sum over j of 1/(l_j+1) less than 2/9. If the paper's truncated sharing sets for alpha_j at level l_j coincide for f and g for every j, show f is identically g. Success is a full derivation from the Nevanlinna theory of Omega, using Lemma 3.1 and the later lemmas.

Taking all five levels equal to 21 gives 5/22, which exceeds 2/9, so the theorem says nothing in that case; all equal to 22 gives 5/23, which is below 2/9, and is covered. A correct statement must keep the weighted sum condition and not replace it with a single per-index threshold.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://periodicos.uem.br/ojs/index.php/BSocParanMat/article/download/81966/751375162403'
PDF_SHA256 = '7d0507378a3fade62e52e03913eece0b9d8677c9ab9b0d61ae3baf64f448d6a7'
EVIDENCE = [(3, 'we give the answer to the Question 2.1'), (3, 'be five distinct small functions and')]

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
