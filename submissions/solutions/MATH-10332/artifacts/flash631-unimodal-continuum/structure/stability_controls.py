"""Check the numerical constants and printed witness in the stability proof."""
from fractions import Fraction as F
import json
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'radial'))
from upper import haugland, score


def hyperbolic_upper(x, parity):
    """Taylor series through degree 8 or 9, then a geometric tail bound."""
    degree=8+parity
    partial=sum(x**j/factorial(j) for j in range(parity,degree+1,2))
    first=x**(degree+2)/factorial(degree+2)
    ratio=x*x/((degree+3)*(degree+4))
    return partial+first/(1-ratio)


def check():
    if not (hyperbolic_upper(F(1),1)<F(6,5)
            and hyperbolic_upper(F(1),0)<F(155,100)
            and hyperbolic_upper(F(1,2),0)<F(113,100)):
        raise ArithmeticError('hyperbolic estimates')
    if F(1,480)/(1-F(1,168))>=F(1,450):
        raise ArithmeticError('even-transform remainder')
    bound=(2*F(13,25)*F(6,5)+F(11,10))/(F(263,10000)-F(2,450))+F(3,5)
    if bound>=109:
        raise ArithmeticError('transform error constant')
    p=haugland()
    w=F(2,len(p))
    direct=w*sum(2*x*(1-x) for x in p)
    reverse=w*sum(x*y+(1-x)*(1-y) for x,y in zip(p,reversed(p)))
    if not (score(p)[0]<F('0.380927') and direct+reverse==2
            and direct==F(224224778738076382603963538929,510000000000000000000000000000)
            and F('0.43965')<direct<reverse):
        raise ArithmeticError('Haugland distances or peak')
    return {'orientedTransformConstantUpper':str(bound),
            'limitingDirectDistance':str(direct),'limitingReverseComplementDistance':str(reverse)}


if __name__=='__main__':
    print(json.dumps(check()))
