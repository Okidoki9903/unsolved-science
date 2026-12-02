"""Use the same cactus with a shorter spine when Hilton's surplus is positive."""
from pathlib import Path
from runpy import run_path


build = run_path(str(Path(__file__).with_name("bridge.py")))["build"]


def build_with_absorption(m, e, parents, choose=None, *, sites=(), vertex_sites=(), groups=()):
    """Preserve the requested graph. In the absorbed case, callback step 0 places its first triangle."""
    groups,sites = tuple(groups),tuple(sites)
    if e!=2 or not groups:
        return build(m,e,parents,choose,sites=sites,vertex_sites=vertex_sites,groups=groups)
    q = left = 0
    for a,r in groups:
        left += r*((a-q)%2)
        q += r
    if left<=q//2:
        return build(m,e,parents,choose,sites=sites,vertex_sites=vertex_sites,groups=groups)

    lower,upper = (m+3)//4+1,m//2
    if (not parents or any(not lower<=j<=upper for j in sites)
        or any(not lower<=a<=a+r-1<=upper for a,r in groups)):
        raise ValueError("input outside endpoint absorption window")
    host_count = 2+len(sites)
    # The old initial root is the first child of the absorbed triangle.
    expanded = (0,*(host_count if p==0 else p+2 if p>=host_count else p for p in parents))
    return build(m,e,expanded,choose,sites=tuple(j-1 for j in sites),
                 vertex_sites=vertex_sites,groups=tuple((a-1,r) for a,r in groups))
