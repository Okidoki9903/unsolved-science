"""Literal rational checks of mass restoration and step-profile interpolation."""

from copy import deepcopy
from fractions import Fraction as F
from math import floor
from pathlib import Path
from random import Random
import cmath
import json

from transfer_bounds import check_lower, check_upper, require


def correlations(p,q,n):
    width = len(p)
    return [sum(p[j]*q[(j+d)%width] for j in range(width))/n for d in range(width)]


def restore(p,b,n):
    split = 2*n
    remainder = sum(p[split:])
    new = list(p[:split])
    for i, value in enumerate(b[:split]):
        growth = min(remainder,1-value)
        new[i] += growth
        remainder -= growth
    require(remainder == 0, 'could not restore full mass')
    return new+[F(0)]*split, [1-x for x in new]+[F(0)]*split


def literal_overlap(p,q,n,shift):
    length = F(1,n)
    total = F(0)
    for j,x in enumerate(p[:2*n]):
        for k,y in enumerate(q[:2*n]):
            if x == 0 or y == 0:
                continue
            lo = max(j*length,k*length-shift)
            hi = min((j+1)*length,(k+1)*length-shift)
            if hi > lo:
                total += x*y*(hi-lo)
    return total


def rational_controls():
    rng = Random(10332)
    profiles = shift_tests = losing_count_tests = 0
    for n in (1,2,3,4,5,8):
        count = 4*n
        for sample in range(7):
            left = [F(1) if sample == 0 else F(1,2) if sample == 1 else F(rng.randrange(21),20)
                    for j in range(2*n)]
            b = left+[1-x for x in left]
            p = [F(0)]*count
            order = list(range(count))
            if sample >= 2:
                rng.shuffle(order)
            if sample == 1:
                order.reverse()
            remaining = F(n)
            for j in order:
                p[j] = min(remaining,b[j]); remaining -= p[j]
            q = [x-y for x,y in zip(b,p)]
            new_p,new_q = restore(p,b,n)
            require(sum(p) == sum(q) == sum(new_p) == sum(new_q) == n, 'mass restoration')
            require(new_p[2*n:] == new_q[2*n:] == [0]*(2*n), 'exterior persists')
            require(all(new_p[j]+new_q[j] == 1 for j in range(2*n)), 'interior total differs')
            require(sum(new_p[j]-p[j] for j in range(2*n)) == sum(p[2*n:]), 'p restoration amount')
            require(sum(new_q[j]-q[j] for j in range(2*n)) == sum(q[2*n:]), 'q restoration amount')
            before,after = correlations(p,q,n),correlations(new_p,new_q,n)
            delta = sum(1-x for x in b[:2*n])/n
            require(all(y-x <= delta for x,y in zip(before,after)), 'lag increased by more than delta')
            for j in range(-2*n,2*n):
                for fraction in (F(0),F(1,3)):
                    step = (j+fraction)/n
                    interpolated = (1-fraction)*after[j%count]+fraction*after[(j+1)%count]
                    require(literal_overlap(new_p,new_q,n,step) == interpolated, 'literal step interpolation')
                    shift_tests += 1
            require(literal_overlap(new_p,new_q,n,F(2)) == after[2*n] == 0, 'support boundary')
            profiles += 1
        for j in range(-6*n,6*n+1):
            u = F(j,3*n)
            count_out = sum(not 0 <= ((F(2*i+1,2*n)-u)%4) < 2 for i in range(2*n))
            require(count_out == floor(n*abs(u)+F(1,2)), 'signed circular crossing count')
            losing_count_tests += 1
    return dict(profiles=profiles, stepShifts=shift_tests, circularCrossingCounts=losing_count_tests)


def trapezoid_controls():
    tests = 0
    for n in range(1,9):
        positions = [(j+.5)/n for j in range(4*n)]
        degree = 2*n-1
        a = {k:complex((k*k+1)/83,k/71) for k in range(-degree,degree+1)}
        b = {k:complex((2*k*k+1)/97,-k/53) for k in range(-degree,degree+1)}
        for delta in (0.,1/(3*n),-7/(4*n)):
            sample = sum(sum(a[k]*cmath.exp(1j*k*cmath.pi*t/2) for k in a)*
                         sum(b[k]*cmath.exp(1j*k*cmath.pi*(t+delta)/2) for k in b)
                         for t in positions)/n
            integral = 4*sum(a[-k]*b[k]*cmath.exp(1j*k*cmath.pi*delta/2) for k in b)
            require(abs(sample-integral) < 1e-9*max(1,abs(integral)), 'product quadrature missed a mode')
            tests += 1
        # At degree 2n, cos(pi*n*x) vanishes at every sample midpoint.
        alias = sum((cmath.cos(cmath.pi*n*x)**2).real for x in positions)/n
        require(abs(alias) < 1e-18 and abs(2-alias) > 1, 'aliasing control did not fail quadrature')
    return dict(validProductQuadratures=tests, degreeTwoNAliasing=8)


def certificate_controls():
    cert = json.loads(Path(__file__).with_name('certificates.json').read_bytes())[0]
    wrong = deepcopy(cert['lowerCertificates'][0])
    wrong['diag'] = [0]*(4*cert['n'])
    wrong['lagGroups'] = [1]+[0]*(2*cert['n'])
    point = deepcopy(cert['upperCandidate'])
    point['p'][0] += 1
    failed = 0
    for check in (lambda: check_lower(wrong),lambda: check_upper(point,cert['n'])):
        try:
            check()
        except ValueError:
            failed += 1
        else:
            raise ValueError('invalid certificate passed')
    return dict(tamperedCertificatesRejected=failed)


if __name__ == '__main__':
    print(json.dumps(rational_controls()|trapezoid_controls()|certificate_controls(),separators=(',',':')))
