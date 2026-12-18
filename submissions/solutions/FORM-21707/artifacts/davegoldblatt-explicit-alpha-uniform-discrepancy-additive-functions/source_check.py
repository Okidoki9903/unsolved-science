"""About an unsolved problem involving normal numbers

The authors prove (2.1) for almost all α (Theorem 1, deduced from Theorem 2) and show q-normality is necessary. Sufficiency of q-normality and the construction of any explicit α remain open.

Open problem, Section 2: exhibit an explicitly described real α such that the supremum over all additive functions h of the discrepancy D(z_1(h,α),…,z_N(h,α)) tends to 0 as N → ∞. Here z_n(h,α) is the sequence of Theorem 1, the special case of Theorem 2's w_n = h(n) + r_n α; the excerpt does not print the z_n formula. Success requires a named or computable α together with a proof of convergence uniform in h; an almost-everywhere existence statement does not count.

Taking a known explicit q-normal number and checking only h ≡ 0 is insufficient. Remark 1 shows q-normality is necessary via h ≡ 0, but its sufficiency for all additive h is exactly the unproved Conjecture.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://ac.inf.elte.hu/Vol_044_2015/doi/227_44.pdf'
PDF_SHA256 = '42f5e8a06ddc1665a33a3e64043908fd12a300ede79578df2ca064a13f8ce0ba'
EVIDENCE = [(3, 'interesting conjecture and an unsolved problem related to Theorem'), (3, 'can only hold if α is a q-normal number')]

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
