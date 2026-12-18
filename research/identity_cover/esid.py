"""Four Elsholtz-Tao identity types: definitions, derived modulus/class, and checks."""
import math

def covers(t, p, n):
    """straight from the definitions"""
    if t == 'I1':  a, b, e = p; return (a+b) % e == 0 and (n*e+1) % (4*a*b) == 0
    if t == 'II1': a, b, e = p; return (a+b) % e == 0 and (n+e) % (4*a*b) == 0 and n + e > 0
    if t == 'I2':
        a, d, e = p
        if (n*e+1) % (4*a*d): return False
        b = (n*e+1)//(4*a*d); return b >= 1 and (a+b) % e == 0
    if t == 'II2':
        a, d, e = p
        if (n+e) % (4*a*d): return False
        b = (n+e)//(4*a*d); return b >= 1 and (a+b) % e == 0

def mod_class(t, p):
    """derived: (M, c) such that, for large n, covers(t,p,n) <=> n = c mod M; None if it covers nothing"""
    a, x, e = p
    if t in ('I1', 'II1'):
        if (a+x) % e: return None
        M = 4*a*x
        if t == 'II1': return M, (-e) % M
        if math.gcd(e, M) > 1: return None
        return M, (-pow(e, -1, M)) % M
    if t == 'I2':
        if (4*a*a*x + 1) % e: return None
        M = 4*a*x; return M, (-pow(e, -1, M)) % M
    M = 4*a*x*e; return M, (-4*a*a*x - e) % M

def vL(m, L):
    k = 0
    while m % L == 0: m //= L; k += 1
    return k

if __name__ == '__main__':
    # check derived modulus/class against the definitions: minimal period and covered set on a window of large n
    n0 = 10**7; cnt = 0
    for t in ('I1', 'II1', 'I2', 'II2'):
        for a in range(1, 7):
            for x in range(1, 7):
                for e in range(1, 10):
                    p = (a, x, e); P = 4*a*x*e
                    cov = [covers(t, p, n) for n in range(n0, n0 + 2*P)]
                    mc = mod_class(t, p)
                    if mc is None: assert not any(cov), (t, p); continue
                    M, c = mc
                    assert cov == [(n - c) % M == 0 for n in range(n0, n0 + 2*P)], (t, p)
                    per = next(q for q in range(1, P+1) if P % q == 0 and cov[:P] == cov[q:q+P])
                    assert per == M, (t, p, per, M); cnt += 1
    print(f"derived modulus and class agree with the definitions (and modulus is the minimal period) for {cnt} nonempty identities")
