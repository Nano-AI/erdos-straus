"""Step 0: every solution x<=y<=z of 4/p = 1/x+1/y+1/z (p prime < 2000) arises from Type I or Type II."""
import random
from fractions import Fraction as F

def factor(m):
    f = {}; q = 2
    while q * q <= m:
        while m % q == 0: f[q] = f.get(q, 0) + 1; m //= q
        q += 1
    if m > 1: f[m] = f.get(m, 0) + 1
    return f

def divisors(f):
    ds = [1]
    for q, k in f.items(): ds = [d * q**i for d in ds for i in range(k + 1)]
    return ds

def solutions(p):
    out = []
    for x in range(p // 4 + 1, 3 * p // 4 + 1):
        A = 4 * x - p
        if A <= 0: continue
        Bv = p * x
        f = factor(x); f[p] = f.get(p, 0) + 1
        f2 = {q: 2 * k for q, k in f.items()}
        for u in divisors(f2):
            if u > Bv: continue
            v = Bv * Bv // u
            if (u + Bv) % A or (v + Bv) % A: continue
            y, z = (u + Bv) // A, (v + Bv) // A
            if y >= x: out.append((x, y, z))
    return out

def gcd(a, b):
    while b: a, b = b, a % b
    return a

def typeI(p, x, y, z):   # p | z only: x=adc, y=bdc, z=p*a*b*d, c=(a+b)/e, 4abd = pe+1
    for m in divisors(factor(gcd(x, y))):
        a, b = x // m, y // m
        if z % (p * a * b) or m % (z // (p * a * b)): continue
        d = z // (p * a * b); c = m // d
        if (a + b) % c: continue
        e = (a + b) // c
        if 4 * a * b * d == p * e + 1: return (a, b, d, e)

def typeII(p, x, y, z):  # p | y, p | z, p !| x: x=abd, y=p*a*d*c, z=p*b*d*c, 4abd = p+e
    for m in divisors(factor(gcd(y // p, z // p))):
        a, b = y // (p * m), z // (p * m)
        if x % (a * b) or m % (x // (a * b)): continue
        d = x // (a * b); c = m // d
        if (a + b) % c: continue
        e = (a + b) // c
        if 4 * a * b * d == p + e: return (a, b, d, e)

if __name__ == '__main__':
    # forward direction: random parameter sets give valid solutions (also proved by the 2-line algebra)
    random.seed(1)
    for _ in range(20000):
        a, b, d, n = (random.randint(1, 50) for _ in range(4))
        for e in [e for e in range(1, a + b + 1) if (a + b) % e == 0]:
            c = (a + b) // e
            if 4*a*b*d == n*e + 1: assert F(1, a*d*c) + F(1, b*d*c) + F(1, n*a*b*d) == F(4, n)
            if 4*a*b*d == n + e:   assert F(1, a*b*d) + F(1, n*a*d*c) + F(1, n*b*d*c) == F(4, n)
    primes = [q for q in range(2, 2000) if all(q % r for r in range(2, int(q**.5) + 1))]
    total = nI = nII = 0; missing = []
    for p in primes:
        S = solutions(p)
        # brute-force cross-check of the solver for small p
        if p < 120:
            bf = [(x, y, z) for x in range(1, p + 1) for y in range(x, 2*p*p) for z in [None]
                  if F(4, p) - F(1, x) - F(1, y) > 0 and (F(4, p) - F(1, x) - F(1, y)).numerator == 1
                  and (F(4, p) - F(1, x) - F(1, y)).denominator >= y
                  for z in [(F(4, p) - F(1, x) - F(1, y)).denominator]]
            bf = [t for t in bf if F(4, p) - F(1, t[0]) > 0]
            assert sorted(S) == sorted(bf), (p, set(S) ^ set(bf))
        for x, y, z in S:
            assert F(1, x) + F(1, y) + F(1, z) == F(4, p)
            total += 1
            divs = [t for t in (x, y, z) if t % p == 0]; rest = [t for t in (x, y, z) if t % p]
            if len(divs) == 1: r = typeI(p, rest[0], rest[1], divs[0]); nI += r is not None
            elif len(divs) == 2: r = typeII(p, rest[0], divs[0], divs[1]); nII += r is not None
            else: r = None
            if r is None: missing.append((p, x, y, z))
    print(f"primes < 2000: {len(primes)}, solutions {total}, Type I {nI}, Type II {nII}, not arising: {len(missing)} {missing[:20]}")
