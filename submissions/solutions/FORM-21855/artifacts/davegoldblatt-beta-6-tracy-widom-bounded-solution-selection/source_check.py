"""On the Open Question of The Tracy-Widom Distribution of β-Ensemble With β=6

The paper claims proofs of global smoothness on a neighbourhood of the positive c2-axis (Theorem 1.2) and of boundedness exactly at c1=c2=0 (Theorem 1.3). The full extent of R_smooth and its boundary with the singular region are shown only numerically in Figure 1, not proved.

Reproduce Theorems 1.2 and 1.3 (PDF pages 4–5) for β=6. For the solutions (q2, α) of the coupled first-order ODE fixed by the asymptotics (1.18)–(1.19) at t=+∞ with parameters (c1, c2), prove that for (c1, c2) in a neighbourhood R_smooth of the positive c2-axis including the origin the solution is smooth on the whole real line with asymptotics (1.16)–(1.17) at t=−∞. Then prove that the associated F(β=6; x, t) is bounded if and only if c1=c2=0, so that by the uniqueness statement of Theorem 1.1 this choice is the Bloemendal–Virág solution and F6 is given by formula (1.22).

Take c1=0 and c2>0 on the positive c2-axis: Theorem 1.2 makes the solution globally smooth and c1=0 secures boundary condition (1.7), yet Theorem 1.3 says the resulting F is not bounded, so it is not the Tracy–Widom solution. A submission proving only global smoothness leaves F6 non-unique and is insufficient.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1812.00522'
PDF_SHA256 = '8d31a45507b02eb683d22eaf96817f7a27d66eae2d2ca3c82513fcb77853bb49'
EVIDENCE = [(4, 'gives positive answers to the open questions'), (5, 'guarantees it is a bounded solution')]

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
