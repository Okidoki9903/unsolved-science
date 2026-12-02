"""Exact-formula illustration for the AKP chain x0'=x0(x1-1), x1'=x1(x2-1), x2'=-x2 from x(0)=(1,1,K):
x2=K e^-t, x1=exp(-t+K(1-e^-t)), ln x0(t)=int_0^t (x1-1). Prints ln x0(2) vs the proven lower bound
exp(0.632K-2)-2 and vs log of the start-point size; any V with V >= k*ln|x| - C and V(1,1,K) <= poly(K)
must violate V(x(2)) <= V(x(0)) once K is large."""
import math
def x1(t, K): return math.exp(-t + K * (1 - math.exp(-t)))
def lnx0(T, K, n=20000):
    h = T / n; s = 0.0
    for i in range(n + 1):
        w = 1 if i in (0, n) else (4 if i % 2 else 2)
        s += w * (x1(i * h, K) - 1)
    return s * h / 3
print(f"{'K':>4} {'ln x0(2)':>14} {'bound e^(0.632K-2)-2':>22} {'ln|x(0)|':>10}")
for K in (2, 4, 6, 8, 10, 12, 15, 20):
    print(f"{K:>4} {lnx0(2, K):>14.4g} {math.exp((1 - math.exp(-1)) * K - 2) - 2:>22.4g} {math.log(math.sqrt(2 + K * K)):>10.3g}")
