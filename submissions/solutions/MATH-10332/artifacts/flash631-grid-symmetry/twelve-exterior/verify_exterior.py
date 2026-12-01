"""Replay the global twelve-cell exclusion, from literal pair counts and rationals."""

from collections import Counter
from fractions import Fraction
import json
from math import ceil, floor
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "twelve-global"), str(HERE.parent / "twelve-basin")]
import independent
import verify_basin
from stationary import full_point
from verify_branch import verify as verify_stationary


def slab_faces(record, data):
    # The outside tree uses the complementary image of the KKT root.
    # Its two fixed rims and four fixed odd coordinates have zero uncertainty.
    denom = data["denominator"]
    assert denom == independent.M
    radius = Fraction(1, record["radiusDenominator"])
    roots = [Fraction(k,record["scale"]) for k in record["center"][:6]]
    centers = [-v for v in full_point(roots)]
    errors = full_point([radius]*6)
    errors[0] = 0
    faces = []
    for row, width in zip(data["transform"],data["proposals"]["tilted"]["halfwidths"], strict=True):
        assert all(type(k) is int for k in row) and len(row) == 11
        # Match the conservative enclosure used by the generator. Also check
        # its implication using only the six coordinates that can vary.
        center = sum(q*v for q,v in zip(row,centers))
        err = sum(abs(q) for q in row)*radius
        true_err = sum(abs(q)*v for q,v in zip(row,errors))
        lo, hi = ceil(center+err-width), floor(center-err+width)
        assert lo < hi and center+true_err-lo <= width and hi-center+true_err <= width
        faces.extend([(lo,*[-q for q in row]),(-hi,*row)])
    assert len(faces) == 22
    return faces


def upper_on_box(face,box):
    return face[0]*independent.M + sum(max(q*lo,q*hi)
        for q,(lo,hi) in zip(face[1:],box[:5]+box[6:],strict=True))


def check_side(box,face,node,target,counts):
    if "empty" in node:
        assert node == {"empty":True} and upper_on_box(face,box)<0
        counts["empty"]+=1
        return
    if "split" in node:
        i,mid = node["split"]
        assert type(i) is int and 0<=i<12 and type(mid) is int
        lo,hi = box[i]
        assert lo<mid<hi and len(node["children"])==2
        for child,sub in zip(node["children"],[(lo,mid),(mid,hi)],strict=True):
            check_side(box[:i]+[sub]+box[i+1:],face,child,target,counts)
        return
    offset=node.get("extraOffset",0)
    assert type(offset) is int and offset>=0
    relaxed=(face[0]+offset,*face[1:])
    assert "cert" in node and independent.check_leaf(box,node["cert"],target,[relaxed])
    counts["positiveGram"]+=1


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O so all certificate assertions are checked.")
    base = json.loads((HERE/"outside-tree.json").read_bytes())
    exterior = json.loads((HERE/"outside-faces.json").read_bytes())
    record,data,den,transform = verify_basin.read_data()
    local = verify_stationary(record)
    model = verify_basin.setup(record,transform)
    region = verify_basin.check_region(data["proposals"]["tilted"],"tilted",model,transform,den)
    assert Fraction(region["curvatureInTiltedCoordinates"])>0
    target=Fraction(base["target"])
    assert Fraction(local["rootInterval"][1])<target
    assert independent.verify_localization(target)>=target
    pending=[]
    ordinary=independent.audit(base["tree"],independent.ROOT,target,pending)
    faces=slab_faces(record,data)
    assert set(exterior)=={f"{j}.{k}" for j in range(len(pending)) for k in range(len(faces))}
    counts=Counter()
    for j,box in enumerate(pending):
        for k,face in enumerate(faces):
            check_side(box,face,exterior[f"{j}.{k}"],target,counts)
    assert ordinary and pending and counts["positiveGram"]
    print(json.dumps({"interval":local["rootInterval"],"separationThreshold":str(target),
                      "ordinaryLeaves":ordinary,"remainingBoxes":len(pending),
                      "orientedFaces":len(faces),"exteriorCases":len(exterior),**counts,
                      "globalMinimizingOrbitSize":local["distinctOrbitSize"]}))


if __name__=="__main__":
    main()
