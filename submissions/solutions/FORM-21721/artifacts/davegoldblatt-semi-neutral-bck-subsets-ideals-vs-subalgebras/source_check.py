"""SOLUTION OF AN UNSOLVED PROBLEM IN BCK-ALGEBRA

The authors establish that the semi-neutral part of a BCK-algebra is an ideal (Lemma 1) and that every subalgebra of a semi-neutral BCK-algebra is an ideal (Lemma 2). They also state that a semi-neutral BCK-algebra with n nonzero elements has 2^n ideals/subalgebras (the extracted abstract reads '2n'), i.e. every subset containing o qualifies. The excerpt shows only the sufficiency direction. Example 3 shows that a single class cannot answer both readings of Dudek's question.

Input: a BCK-algebra X. Verify the paper's claim that if every nonzero element is semi-neutral (x*y = x for all x ≠ y), then every subset containing o is both a subalgebra and an ideal (Lemmas 1–2, pages 1 and 6). Then determine, for each reading of Dudek's question separately, whether semi-neutrality is also necessary. Success means an if-and-only-if characterization for the ideal version and a correct, separate statement for the subalgebra version.

Example 3 (page 5) separates the two readings. Its table gives a*b = o and b*a = a, so a is not semi-neutral. Yet every product x*y lies in {o, x, a}, with a arising only as b*a, so every subset containing o is closed under *. However, {o,a} is not an ideal, because b*a = a ∈ {o,a} while b ∉ {o,a}. So semi-neutrality cannot be necessary for the subalgebra version.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.koreascience.or.kr:443/article/JAKO200517317985901.pdf'
PDF_SHA256 = '03068b7444757f494d83795fbd149bb6623a808897154b9659d0f97df3fc1014'
EVIDENCE = [(1, 'in which every subset containing o is a Subalgebra'), (5, 'Example 3 Let X = {o,a,b,c,d,e} be a BCK-algebra')]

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
