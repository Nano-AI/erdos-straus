"""Two remainder candidates per scaled denominator. Run python3 -B research/construction.py."""
from math import gcd, isqrt, lcm
from pathlib import Path


def splits(p, t):
    """Yield every (d, m) with d*m = t² and p+4d divisible by 4t−1."""
    if p < 1 or t < 1:
        raise ValueError("p and t must be positive")
    q = 4*t-1
    if gcd(p, q) != 1:
        return
    d = (-t*p) % q
    if 0 < d <= t and t*t % d == 0:
        yield d, t*t//d
    m = (-t*pow(p, -1, q)) % q
    # d=m=t was already considered in the first test.
    if 0 < m < t and t*t % m == 0:
        yield t*t//m, m


def witness(p, t, d, m):
    q = 4*t-1
    x, rx = divmod(p*t+d, q)
    Z, rz = divmod(p*m+t, q)
    y, z = p*t, p*Z
    if (rx or rz or d*m != t*t or (p+4*d) % q or min(x,y,z) < 1
            or 4*x*y*z != p*(x*y+x*z+y*z)):
        raise ArithmeticError((p, t, d, m))
    return x, y, z


def first(p, limit):
    for t in range(1, limit+1):
        for d, m in splits(p, t):
            return t, d, m, witness(p, t, d, m)
    return None


def check():
    # Compare against all divisors, including cases where p is composite.
    for t in range(1, 51):
        ds = [d for d in range(1, t*t+1) if t*t % d == 0]
        for p in range(1, 4*t):
            expected = {(d, t*t//d) for d in ds if (p+4*d) % (4*t-1) == 0}
            actual = list(splits(p,t))
            assert len(actual) == len(expected) and set(actual) == expected
            for d,m in actual:
                witness(p, t, d, m)
    # Exact first t by two simultaneous congruences.
    for T in (3, 5, 6):
        q = 4*T-1
        M = lcm(*range(1, q))
        p = 1 + M*((-2*pow(M, -1, q)) % q)
        while any(p % d == 0 for d in range(2, isqrt(p)+1)):
            p += q*M
        assert p % 840 == 1 and p % M == 1 and p % q == q-1
        assert first(p,T)[:3] == (T,T,T)
        print(f'First t = {T} forced for prime {p}')
    rows = (Path(__file__).resolve().parents[1] / 'three_routes_1e11.txt').read_text()
    late = rows.split('all p with first combined round >= 9 ')[1].splitlines()[1:]
    assert len(late) == 30
    results = {}
    for row in late:
        p = int(row.split()[0])
        t,d,m,triple = first(p, 100)
        assert p > 4*t*t and 0 < triple[0] < triple[1] < triple[2]
        results[p] = t
        print(f'{p}   t={t}, d={d}, m={m}   {triple}')
    assert len(results) == 30 and max(results.values()) == 90
    print(f'Checked {len(results)} late primes. Largest first t = {max(results.values())}.')


if __name__ == '__main__':
    check()
