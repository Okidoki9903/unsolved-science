"""SOME OPEN PROBLEMS IN COMPUTATIONAL ALGEBRAIC GEOMETRY

Survey (2007) states as open: equations for genus 14 and 17 Hurwitz curves. Known there: Klein quartic and Macbeath curve equations. Later literature is not covered by this excerpt.

Input: a genus g curve over an algebraically closed field of characteristic zero with exactly 84(g−1) automorphisms, for g=14 (automorphism group of order 1092) and optionally g=17 (order 1344) (Problem 7, Section 3.2). Task: produce explicit defining equations for each such curve, for example a canonical model in projective space. Success means the equations come with a verification that they define a curve of the stated genus (after normalization, if the model is singular) on which a group of order 84(g−1) acts by automorphisms.

Equations for the Klein quartic (genus 3) or Macbeath's curve (genus 7) do not count, because the source states these are already the only Hurwitz curves with known equations. Attempts at other genera g≤19 are rejected, since the source states Hurwitz curves there occur only for g=14 and g=17 beyond those cases.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://our.oakland.edu/bitstreams/6ec8b6f5-ac2c-4cef-8706-ae7cdaacba7d/download'
PDF_SHA256 = '96df784516641774bf9e85f6d01af2742f334244641d2ac7a289a48def22b378'
EVIDENCE = [(13, 'Compute equations for the Hurwitz curves of genus 14'), (13, 'are the only Hurwitz curves whose equations are known')]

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
