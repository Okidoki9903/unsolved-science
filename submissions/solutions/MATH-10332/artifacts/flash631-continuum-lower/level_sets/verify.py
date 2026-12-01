"""Measure of the set of nearly maximizing shifts, using fixed rational thresholds."""

from fractions import Fraction as F
import gzip
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIGEST = "5e214152f7d97f1dd48aca96a68e698776ed63075869c243a573dd945d105cfb"


def positive_area(a, b):
    """Area over a unit interval under the positive part of the linear interpolant."""
    if a >= 0 and b >= 0:
        return (a+b)/2
    if a <= 0 and b <= 0:
        return F(0)
    return max(a,b)**2 / (2*abs(a-b))


def measure_bound(row, cap, level, region, tau):
    step = F(2,row["n"])
    w = [F(v) for v in row["mu"]]
    zero = F(0)
    npos = sum(max(v,zero) for v in w)-(max(w[0],zero)+max(w[-1],zero))/2
    base = F(row.get("cert_lb_arb_lower",row.get("cert_lb_float64")))
    if base > cap:
        return None
    mass = excess = F(0)
    for j,(a,b) in enumerate(zip(w,w[1:])):
        x = -2+j*step
        y = x+step
        a,b = a/step,b/step
        area = step*positive_area(a,b)
        mass += area
        l,r = max(x,region[0]),min(y,region[1])
        if l >= r:
            excess += area
            continue
        left = a+(b-a)*(l-x)/step
        right = a+(b-a)*(r-x)/step
        excess += (l-x)*positive_area(a,left)+(y-r)*positive_area(right,b)
        excess += (r-l)*positive_area(left-tau,right-tau)
    return ((npos*base-level*mass)/(cap-level)-excess)/tau


def main():
    file = ROOT/"source"/"cert_global_pure_h_v3.json.gz"
    raw = gzip.decompress(file.read_bytes())
    if sha256(raw).hexdigest() != DIGEST:
        raise ValueError("source certificate checksum mismatch")
    rows = json.loads(raw)["leaves"]
    # Each line gives a cap, threshold, interval, clipping height and claimed
    # measure. Both orientations are checked because the source uses reflection.
    tests = [
        (".381", ".38", "-2", "2", ".74", ".69047"),
        (".381", ".38", "0", "2", ".92", ".10457"),
        (".38086", ".38", "-2", "2", ".625", ".84210"),
        (".38086", ".38", "0", "2", ".85", ".23123"),
        (".38086", ".38", "-.8", ".8", ".65", ".79742"),
        (".38086", ".3805", "-2", "2", ".925", ".38037"),
    ]
    for entry in tests:
        cap,level,l,r,tau,claimed = map(F,entry)
        proven = [v for row in rows for interval in {(l,r),(-r,-l)}
                  if (v:=measure_bound(row,cap,level,interval,tau)) is not None]
        if not proven or min(proven)<=claimed:
            raise ValueError("measure bound did not verify")
        print(f"cap {cap}, level {level}, interval [{l},{r}], measure > {claimed}")


if __name__ == "__main__":
    main()
