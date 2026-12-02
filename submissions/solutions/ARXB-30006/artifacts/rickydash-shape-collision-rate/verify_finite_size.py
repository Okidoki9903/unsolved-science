"""Replay the reported endpoints by directed decimal arithmetic at the raw probability scale."""

import json
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from pathlib import Path

from certify import moment


DOWN = Context(prec=43, rounding=ROUND_FLOOR)
UP = Context(prec=43, rounding=ROUND_CEILING)
SEED = 52


def decimal_enclosure(value, context):
    return context.divide(D(value.numerator), D(value.denominator))


def tables(nmax):
    hlow = [D(0)]
    hhigh = [D(0)]
    for n in range(1,nmax+1):
        for row, ctx in ((hlow,DOWN),(hhigh,UP)):
            row.append(ctx.add(row[-1],ctx.divide(D(1),D(n))))

    def seed(order, ctx):
        return [D(0)]+[decimal_enclosure(moment(order,n)/n**order,ctx) for n in range(1,SEED+1)]

    def reciprocal_power(n, order, ctx, opp):
        h = hhigh[n] if ctx is DOWN else hlow[n]
        denominator = D(1)
        for _ in range(order):
            denominator = opp.multiply(denominator,h)
        return ctx.divide(D(1),denominator)

    yhi = seed(8,UP)
    ylo_seed = seed(8,DOWN)
    for n in range(SEED+1,nmax//2+1):
        with localcontext(UP):
            squares = sum((yhi[i]*yhi[n-i] for i in range(1,(n+1)//2)),D(0))
            if n%2==0:
                squares += yhi[n//2]*yhi[n//2]/2
            yhi.append(squares*reciprocal_power(n-1,8,UP,DOWN))

    lo, hi = seed(4,DOWN), seed(4,UP)
    for n in range(SEED+1,nmax+1):
        for row, ctx, opp in ((lo,DOWN,UP),(hi,UP,DOWN)):
            with localcontext(ctx):
                pairs = sum((row[i]*row[n-i] for i in range(1,(n+1)//2)),D(0))
                if n%2==0:
                    m=n//2
                    opposite = yhi[m] if ctx is DOWN else (ylo_seed[m] if m<=SEED else D(0))
                    square = row[m]*row[m]
                    corrected = square-opp.multiply(D('0.875'),opposite)
                    pairs += max(square/8,corrected)/2
                row.append(pairs*reciprocal_power(n-1,4,ctx,opp))
    return lo,hi,hlow,hhigh


def scaled(row,n,r,ctx,opp):
    rate = decimal_enclosure(r,opp)
    power = D(1)
    result = [F(0)]
    for i in range(1,n+1):
        power = opp.multiply(power,rate)
        result.append(F(ctx.divide(row[i],power)))
    return result


def run():
    certificate=json.loads(Path(__file__).with_name('finite-size-checks.json').read_text())
    intervals=certificate['four_unordered_trees']['intervals']
    lo,hi,hlow,hhigh=tables(max(r['leaves'] for r in intervals))
    for report in intervals:
        n=report['leaves']
        low=scaled(lo,n,F(report['strict_lower']),DOWN,UP)
        high=scaled(hi,n,F(report['strict_upper']),UP,DOWN)
        h0,h1=F(hlow[n]),F(hhigh[n])
        assert sum(low)>16*(1+1/h0)**8*h1**4
        prefix=[F(0)]
        for value in high[1:]:
            prefix.append(prefix[-1]+value)
        tail=sum(high[i]*(prefix[-1]-prefix[n-i]) for i in range(1,n+1))
        gap=h0**4-prefix[-1]
        assert gap>0 and gap*gap>tail
    last=intervals[-1]
    rho4_lo,rho4_hi=F(last['strict_lower']),F(last['strict_upper'])
    rho2_lo,rho2_hi=F(43175,100000),F(43176,100000)
    assert F(14529,10000)**2*rho4_hi < rho2_lo**2
    assert F(14544,10000)**2*rho4_lo > rho2_hi**2
    print(f"Verified {2*len(intervals)} interval endpoints with a {SEED}-leaf exact seed and "
          f"{DOWN.prec}-digit directed decimal arithmetic. Diagonal radius lies between 1.4529 and 1.4544.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so that each inequality is checked.')
    run()
