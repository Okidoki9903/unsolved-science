"""Traveling waves for nonlinear Schrödinger equations with nonzero conditions at infinity: some results and open problems

Established in the source: Theorem 2.4 (nonexistence for c²>v_s² under the stated inequality) and Theorem 3.1 (existence for N≥3, 0<c<v_s). The paper's own list of open problems is not in the excerpt, so this record asserts no residual open question.

Inputs: N≥2; a nonlinearity F satisfying (C1) of Section 2 (which includes F'(r0²)<0) and (C2) (F(s) ≤ −C s^a for large s, where a is the source's exponent, also written α); a speed c with c²>v_s²; and some α in [−1+((N−3)/(N−1))(1−v_s²/c²), v_s²/c²] such that sF(s)+(v_s²/2)(s−r0²)+(1−α−v_s²/c²)V(s) ≤ 0 for all s≥0. Task: show that every finite energy solution ψ of the traveling-wave equation (1.4) is constant (Theorem 2.4). Success is a proof that uses only the regularity of Proposition 2.1 and combines the Pohozaev identities (2.1)–(2.2) of Proposition 2.2 with identity (2.4) of Theorem 2.3, following the source hint: multiply (2.2) by 1−v_s²/c² and subtract the result from (2.4). This reproduces an established theorem and is not an open problem.

Reject any nonexistence statement that drops the speed hypothesis c²>v_s². Theorem 3.1 (p.10) gives finite energy traveling waves for every c∈(0,v_s) when N≥3, under (C1) and either (C2) or (C3), so subsonic speeds are outside Theorem 2.4's scope.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://proceedings.centre-mersenne.org/item/10.5802/jedp.71.pdf'
PDF_SHA256 = 'd3a6dd54951c0cd4eabc158ea53872512a790210fb8ae0ad405db2f8c1c57ff3'
EVIDENCE = [(9, 'finite energy traveling wave of (1.1) moving with velocity c'), (10, 'has finite energy traveling waves of speed c')]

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
