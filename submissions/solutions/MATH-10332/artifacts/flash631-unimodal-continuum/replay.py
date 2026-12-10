"""Replay the continuum shape, moment and reconstruction results, using exact arithmetic."""

from fractions import Fraction as F
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(*args):
    output=subprocess.check_output([sys.executable,'-S','-B',*args],cwd=HERE)
    return [json.loads(row) for row in output.splitlines()]


def require(ok,message):
    if not ok:
        raise ValueError(message)


def replay():
    *one_leaves,one_cover=run('onepeak/verify.py','onepeak/certificates.json','--threshold','0.381054')
    one_controls,=run('onepeak/controls.py')
    radial_lower,=run('radial/verify.py','radial/n48.json')
    profiles,=run('radial/upper.py','radial/radial501.json')
    radial_controls,=run('radial/controls.py')
    require(len(one_leaves)==10 and one_cover['coveredPeakPositions']==[['-1','1']],
            'incomplete one-turn cover')
    L1=F(one_cover['uniformLower'])
    LR=F(radial_lower['lower'])
    U=F(profiles['haugland51']['peak'])
    require(L1==F(912245294741647043041,2394000032685282000000),'unexpected one-turn bound')
    require(LR==F('0.381663'),'unexpected radial bound')
    require(U<F('0.380926853433086975') and profiles['haugland51']['mass']=='1',
            'Haugland comparison or balance')
    shared_upper=F(profiles['monotone']['peak'])
    require(max(L1,LR)<=shared_upper<=F('0.381990998347979759'),'shared upper bound failed')
    require(L1-U>F('0.00012798') and LR-U>F('0.00073614'),'strict separation or stability failed')
    moment_bounds,=run('structure/moment_bound.py')
    moment_controls,=run('structure/check_moments.py')
    inverse_controls,=run('structure/inverse.py')
    stability_controls,=run('structure/stability_controls.py')
    require(moment_controls['balancedProfiles']==222 and inverse_controls['profileInversions']==2114,
            'incomplete structural controls')
    return {'structure':{'fourthMoment':moment_bounds,'momentControls':moment_controls,
                         'inverseControls':inverse_controls,'stabilityConstants':stability_controls},
            'oneTurn':{'certificates':one_leaves,'cover':one_cover,'controls':one_controls},
            'radial':{'lower':radial_lower,'controls':radial_controls},'sharedShapeUpper':profiles['monotone'],
            'comparison':{'haugland':profiles['haugland51'],'oneTurnGap':str(L1-U),'radialGap':str(LR-U)}}


if __name__=='__main__':
    print(json.dumps(replay(),indent=2))
