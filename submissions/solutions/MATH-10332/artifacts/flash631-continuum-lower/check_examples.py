"""Independent exact controls from literal overlaps of finite step functions."""
from fractions import Fraction as F
from itertools import combinations


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def square_integral(left, right):
    return (left*left + left*right + right*right)/3


def check_binary_interpolation():
    count = 0
    for n in range(1, 5):
        for first_half in combinations(range(2*n), n):
            a = set(first_half)
            b = set(range(2*n)) - a
            fine_a = {3*i+t for i in a for t in range(3)}
            fine_b = set(range(6*n)) - fine_a
            coarse = {j: sum(i+j in b for i in a) for j in range(-2*n, 2*n+2)}
            check(coarse[0] == 0, "zero lag for a partition")
            for shift in range(-6*n, 6*n+1):
                k, r = divmod(shift, 3)
                exact = sum(i+shift in fine_b for i in fine_a)
                check(exact == (3-r)*coarse[k]+r*coarse[k+1], "signed binary interpolation")
            count += 1
    return count


def check_profile(spins, n, equality=False):
    length = len(spins)
    k = length//n
    check(length == n*k and sum(spins) == 0, "unbalanced or unaligned example")
    f = [(1+F(x))/2 for x in spins]
    cell = F(2, length)
    delta = F(2, n)
    lags = {j: cell*sum(f[i]*(1-f[i+j]) for i in range(max(0, -j), min(length, length-j)))
            for j in range(-length, length+1)}

    def tent(j):
        total = F(0)
        for m in range(j*k-k, j*k+k):
            a, b = lags.get(m, 0), lags.get(m+1, 0)
            c = F(k-abs(m-j*k), k)/delta
            d = F(k-abs(m+1-j*k), k)/delta
            total += cell*(2*a*c+a*d+b*c+2*b*d)/6
        return total

    center = tent(0)
    for j in range(1, n+1):
        pair = tent(j)+tent(-j)
        check(pair <= 6*j*center, ("lag", j, pair, center))
        if equality and (j+1)*delta <= 1:
            check(pair == 6*j*center, ("missing sharpness", j))

    def cells(offset):
        bins, sizes = [], []
        for i in range(n+1):
            left = max(0, i*k-offset)
            right = min(length, (i+1)*k-offset)
            bins.append(F(sum(spins[left:right]), k))
            sizes.append(F(right-left, k))
        return bins, sizes

    q, p, defect = F(0), F(0), F(0)
    for offset in range(k):
        a, c = cells(offset)
        b, d = cells(offset+1)
        qa = [a[0]+a[-1], *a[1:-1]]
        qb = [b[0]+b[-1], *b[1:-1]]
        q += sum(square_integral(x,y) for x,y in zip(qa,qb))/(n*k)
        p += F(sum(spins[i*k+offset] for i in range(n)), n)**2/k
        defect += sum(square_integral(v,w)-square_integral(x,y)
                      for x,y,v,w in zip(a,b,c,d))/k
    check(defect == 2*n*center, ("central random-offset identity", defect, center))
    check(1-p-q >= p*q/2, ("two conditional means", p, q))
    if n*q > 4:
        check(1-q >= F(4, 3*n) and center >= F(1, 3*n), "crossings")
    if equality:
        check(center == F(1, 3*n) and 1-q == F(4, 3*n), "boundary constants")
    return n


def main():
    print("PASS signed third-cell interpolation for", check_binary_interpolation(),
          "balanced words through order four")
    profiles = []
    for n in (6, 8, 10, 18):
        k = 4
        half = n*k//2
        profiles.extend([(n, [-1]*half+[1]*half, True),
                         (n, [0]*(n*k), False),
                         (n, [-1, 1, -1, 1]*n, False)])
        x = [F((11*i*i+5*i+3) % 17 - 8, 8) for i in range(half)]
        profiles.append((n, x+[-t for t in x[1:]+x[:1]], False))
    tests = 0
    for n, values, sharp in profiles:
        tests += check_profile(values, n, sharp)
    print(f"PASS {len(profiles)} exact profiles, {tests} lag pairs, "
          "cell averages, conditional-mean inequality and sharp one-interface cases")


if __name__ == "__main__":
    main()
