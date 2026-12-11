"""Independent interval checks of rounded displacement and its asymptotic constant."""

from fractions import Fraction as F
import json

from flint import acb, arb, ctx
from transfer_bounds import box, require

ctx.prec = 100
ctx.threads = 1
PI = arb.pi()


def ball(q):
    q = F(q)
    return arb(q.numerator)/q.denominator


def leakage(n):
    counts = [n-abs(j) for j in range(1-n,n)]
    shift = n-1
    norm = sum(x*x for x in counts)
    # Reconstruct the kernel spectrum independently by linear convolution.
    coefficients = [sum(counts[i]*counts[k+2*shift-i] for i in range(len(counts))
                        if 0 <= k+2*shift-i < len(counts)) for k in range(1,2*n-1)]

    def antiderivative(u):
        out = u/4
        for k,c in enumerate(coefficients,1):
            out += c*(PI*k*u/2).sin()/(norm*k*PI)
        return out

    result = arb(0)
    for j in range(1,2*n+1):
        a = ball(F(2*j-1,2*n))
        b = ball(min(F(2),F(2*j+1,2*n)))
        result += 2*j*(antiderivative(b)-antiderivative(a))/n
    low,high = zip(*box(n))
    bracket = (2*n-sum(high[:2*n]))/n, (2*n-sum(low[:2*n]))/n
    require(ball(bracket[0]) < result and result < ball(bracket[1]), 'leakage escapes rational box')
    return str(result)


def asymptote():
    stop = 240
    partial = arb(0)
    for j in range(1,stop+1):
        def integrand(z,_):
            w = z*PI/4
            return 3*j*(w.sin()/w)**4/4
        area = acb.integral(integrand,ball(F(2*j-1,2)),ball(F(2*j+1,2)))
        require(area.imag.contains(0) and area.real.is_finite(), 'nonfinite interval integral')
        partial += area.real
    T = ball(F(2*stop+1,2))
    tail_upper = 3*(4/PI)**4*(1/(2*T**2)+1/(6*T**3))/4
    require(ball(F(81070,100000)) < partial and partial+tail_upper < ball(F(81074,100000)),
            'could not enclose the limit constant')
    return dict(finiteIntegral=str(partial), tailUpper=str(tail_upper), certifiedInterval=['0.81070','0.81074'])


if __name__ == '__main__':
    print(json.dumps(dict(finiteLeakage={n:leakage(n) for n in range(2,9)},
                          asymptotic=asymptote()),separators=(',',':')))
