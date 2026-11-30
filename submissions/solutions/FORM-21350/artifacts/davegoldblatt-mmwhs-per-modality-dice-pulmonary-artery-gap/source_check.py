"""Evaluation of algorithms for Multi-Modality Whole Heart Segmentation: An open-access grand challenge

The Dice figures are measured results of submitted algorithms. The two explanations for the hard substructures (shape and appearance variation, variable manual delineation) are offered as possibilities ('could be') and not tested in the excerpt. The excerpt uses the abbreviations PA and AO without expanding them, does not explain the asterisk on UB2*, and omits the test protocol details.

Following the Discussion (Section 5, PDF p. 10), evaluate a whole-heart segmentation method on the challenge CT and MRI data separately, reporting mean Dice with its ± spread and Dice per substructure. Reference points from Section 5.1 are the mean over evaluated methods, 0.872 ± 0.087 (CT) and 0.824 ± 0.102 (MRI), and the best average from one team, 0.908 ± 0.086 (CT, team GUT) and 0.874 ± 0.039 (MRI, team UB2*; the asterisk is not explained in the excerpt). Success is exceeding the best-team average in a stated modality under the same test protocol, with PA (CT) and myocardium, AO and PA (MRI) scores shown explicitly.

A CT result with mean Dice above 0.908 but a PA Dice still much poorer than its other substructures leaves in place the weakness the authors identify. It also says nothing about MRI, where the separate bar is 0.874 and the substructures named as more difficult are myocardium, AO and PA.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1902.07880'
PDF_SHA256 = 'e5efc1e482bfbeec3da6f8a1e7c5d381c59698e5d4cb9e53b778e78328d159c3'
EVIDENCE = [(10, 'in CT WHS the PA segmentation is much poorer'), (10, 'the best average Dices from one team')]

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
