#!/usr/bin/env python3
"""Exhaustively test distinct signatures up to three DEM events."""
import json
from pathlib import Path
import stim

def signature(t):
    d=l=0
    for x in t:
        if x.is_relative_detector_id():d^=1<<x.val
        elif x.is_logical_observable_id():l^=1<<x.val
        else:raise ValueError('undecomposed model expected')
    return d,l

def scan(f):
    m=stim.DetectorErrorModel.from_file(f)
    raw=[signature(a.targets_copy()) for a in m if a.type=='error']
    tab={}
    for a,b in raw:
        if not a and b:return [1,len(raw),1]
        if a in tab and tab[a]!=b:return [2,len(raw),len(tab)]
        tab[a]=b
    get=tab.get
    for i,(a,b) in enumerate(raw):
        for c,d in raw[:i]:
            e=get(a^c)
            if e is not None and e!=(b^d):return [3,len(raw),len(tab)]
    return [None,len(raw),len(tab)]
if __name__=='__main__':
    result={}
    for f in sorted(Path('generated').glob('*.dem')):
        result[f.name]=scan(f)
    print(json.dumps(result,indent=2))
