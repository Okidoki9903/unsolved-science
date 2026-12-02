"""Reconstruct the long path and distinguish vertex and triangle junctions."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from runpy import run_path
import json


HERE = Path(__file__).resolve().parent
audit = run_path(str(HERE/"audit.py"))
build = run_path(str(HERE/"bridge.py"))["build"]
captures = []
audit["Capture"].__init__.__globals__["captures"] = captures
build.__globals__["shared"] = dict(build.__globals__["shared"], Inventory=audit["Capture"])


def main():
    counters = Counter()
    for e in (-1,0,1,2):
        for delta in range(6):
            for types in ("V","VV","VT","TV","VVV","VTV","VVT","TVV","VTTV"):
                s = len(types)
                parents = (0,1,*range(2,s+2),s+3,s+5,2)
                m = max(432,72*(len(parents)+2)+24*s)+delta
                for start in (2*((m+7)//8),2*(m//6),2*(m//4)-6*s):
                    sites = tuple(start+6*i+int(t=="T") for i,t in enumerate(types))
                    vertices = tuple(j for j,t in zip(sites,types,strict=True) if t=="V")
                    def select(step, menu):
                        if len(menu)<(m-38)//24-3*step-s-4:
                            raise ValueError("short donor menu")
                        return menu[-1] if (start+step+delta)%2 else menu[0]
                    stats,n = build(m,e,parents,select,sites=sites,vertex_sites=vertices)
                    graph = captures.pop().rows
                    audit["score"](graph,e,parents,sites,vertices)
                    counters.update(stats)
                    counters["graphs"] += 1
                    counters["triangles"] += n
                    counters["spliced unit with odd terminal phase"] += int(e==-1 and m%3==1 and len(vertices)%2==1)
    # All distinct choices among nearby sites, including spacing two.
    e,m,parents = 0,900,(0,1,2,3,4,2)
    for sites in combinations(range(300,309,2),3):
        for count in (1,2,3):
            for vertices in combinations(sites,count):
                _,n = build(m,e,parents,sites=sites,vertex_sites=vertices)
                graph = captures.pop().rows
                audit["score"](graph,e,parents,sites,vertices)
                counters["graphs"] += 1
                counters["triangles"] += n
                counters["nearby typed arrangements"] += 1
    for wrong in ((), (sites[0],), (sites[-1]+2,)):
        try:
            audit["score"](graph,e,parents,sites,wrong)
        except (ValueError,IndexError):
            counters["rejected altered junction descriptions"] += 1
        else:
            raise ValueError("altered junction description passed")
    for invalid_sites,vertices in (((300,301),(300,)),((301,305),(301,)),((300,304),(302,))):
        try:
            build(m,e,parents,sites=invalid_sites,vertex_sites=vertices)
        except ValueError:
            counters["rejected input controls"] += 1
        else:
            raise ValueError("invalid positions passed")
    return dict(counts=counters,source_sha256={f:sha256((HERE/f).read_bytes()).hexdigest()
                for f in ("bridge.py","audit.py","junction_audit.py","../terminal/check.py")})


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
