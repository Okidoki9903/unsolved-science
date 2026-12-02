"""Check ups.cpp against the Morales-Pak-Panova product formulas (Hook formulas for skew shapes III,
arXiv:1707.00931, ALCO 2 (2019)) at sizes up to 20, where no brute force is possible.
Phi(n) = 1!2!...(n-1)! (superfactorial).
Cor. 1.5 (351624 (x) 1_a) is used as printed. For Cor. 1.4 (1_c x (2413 (x) 1_a)) the printed closed form
disagrees with the paper's own proof, which gives Upsilon = s_mu(1^(2a+c)) with mu = (2a)^a a^a
(hook-content formula): the printed denominator has Phi(2a)^2 where the hook-content product gives
Phi(2a)^3 (they agree only for a = 1, where Phi(2) = 1). We check against the hook-content value
directly, and also print the printed form's ratio."""
import subprocess
from math import factorial, prod
from fractions import Fraction
Phi = lambda n: prod(factorial(i) for i in range(1, n))
def kron(w, k): return [k*(w[i]-1)+a for i in range(len(w)) for a in range(1, k+1)]
def hook_content(mu, N):
    conj = [sum(1 for r in mu if r > j) for j in range(mu[0])]
    v = Fraction(1)
    for i, r in enumerate(mu):
        for j in range(r):
            v *= Fraction(N + j - i, r - j + conj[j] - i - 1)
    return v
def printed_cor14(a, c):
    return Fraction(Phi(4*a+c)*Phi(c)*Phi(a)**4*Phi(3*a)**2, Phi(3*a+c)*Phi(a+c)*Phi(2*a)**2*Phi(4*a))
cases = []
for a in (1, 2, 3):
    s = kron([3,5,1,6,2,4], a)
    cases.append((f"351624 (x) 1_{a}", s, Fraction(Phi(a)**5*Phi(3*a)**2*Phi(5*a), Phi(2*a)**4*Phi(4*a)**2)))
for a in (1, 2, 3, 4):
    for c in range(a+1, a+4):
        if 4*a + c > 20: continue
        w = list(range(1, c+1)) + [c+x for x in kron([2,4,1,3], a)]
        cases.append((f"1_{c} x (2413 (x) 1_{a})", w, hook_content([2*a]*a+[a]*a, 2*a+c)))
inp = "\n".join(" ".join(map(str, w)) for _, w, _ in cases) + "\n"
out = subprocess.run(["./ups", "eval"], input=inp, capture_output=True, text=True).stdout.split("\n")
ok = True
for (name, w, f), got in zip(cases, out):
    good = f.denominator == 1 and int(got) == f.numerator
    ok &= good
    print(f"{name:28s} size {len(w):2d}: ups.cpp {got}  formula {f}  {'OK' if good else 'MISMATCH'}")
print("ALL MATCH" if ok else "MISMATCH FOUND")
for a in (1, 2, 3):
    c = a + 1
    print(f"printed Cor 1.4 / hook-content at a={a}, c={c}: {printed_cor14(a, c) / hook_content([2*a]*a+[a]*a, 2*a+c)}  (Phi(2a) = {Phi(2*a)})")
