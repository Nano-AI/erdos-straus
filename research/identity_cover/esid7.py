"""The three families missing from esid.py (Elsholtz-Tao Prop. 1.9), from the definitions.
   T1b: Type I fix (a,c,f):  4ac | n+f, d=(n+f)/(4ac), f | 4a^2 d+1
   T1c: Type I fix (c,d,f):  4cd | n+f, a=(n+f)/(4cd), f | 4a^2 d+1
   T2b: Type II fix (a,c,d): f=4acd-1, f | n+4a^2 d, e=(n+4a^2 d)/f >= 1, b=c*e-a >= 1"""
import math
from esid import covers as covers4, mod_class

def covers(t, p, n):
    if t in ('I1', 'I2', 'II1', 'II2'): return covers4(t, p, n)
    if t == 'T1b':
        a, c, f = p
        if (n + f) % (4*a*c): return False
        d = (n + f)//(4*a*c); return d >= 1 and (4*a*a*d + 1) % f == 0
    if t == 'T1c':
        c, d, f = p
        if (n + f) % (4*c*d): return False
        a = (n + f)//(4*c*d); return a >= 1 and (4*a*a*d + 1) % f == 0
    if t == 'T2b':
        a, c, d = p; f = 4*a*c*d - 1
        if (n + 4*a*a*d) % f: return False
        e = (n + 4*a*a*d)//f; return e >= 1 and c*e - a >= 1

def residues(t, p):
    """(P0, set of residues mod P0 covered), P0 a multiple of the true period; enumerated from the definitions"""
    if t in ('T1b', 'T1c'):
        x, y, f = p; m = 4*x*y; P0 = m*f
        return P0, {(-f + m*j) % P0 for j in range(f) if covers(t, p, (-f + m*j) % P0 + P0*10**6)}
    if t == 'T2b':
        a, c, d = p; f = 4*a*c*d - 1
        return f, {r for r in [(-4*a*a*d) % f] if covers(t, p, r + f*10**6)}
    mc = mod_class(t, p)
    return (1, set()) if mc is None else (mc[0], {mc[1]})

def period(t, p):
    P0, R = residues(t, p)
    if not R: return None
    for q in sorted(d for d in range(1, P0 + 1) if P0 % d == 0):
        if all((r + q) % P0 in R for r in R): return q

if __name__ == '__main__':
    # check residues()/period() against a brute-force scan of the definitions on a window of large n
    n0 = 10**7; cnt = 0
    for t in ('T1b', 'T1c', 'T2b'):
        for x in range(1, 6):
            for y in range(1, 6):
                for z in range(1, 12):
                    p = (x, y, z); P0, R = residues(t, p)
                    cov = [covers(t, p, n) for n in range(n0, n0 + 2*P0)]
                    assert cov == [(n % P0) in R for n in range(n0, n0 + 2*P0)], (t, p)
                    if R:
                        q = period(t, p); assert all(cov[i] == cov[i + q] for i in range(P0)); cnt += 1
    print(f"T1b/T1c/T2b: residue sets agree with direct scans; periods computed for {cnt} nonempty identities")
    # some examples of the structure
    for t, p in [('T1c', (1, 1, 5)), ('T1c', (1, 2, 17)), ('T1b', (1, 3, 5)), ('T2b', (1, 1, 3))]:
        P0, R = residues(t, p); print(f"  {t}{p}: P0={P0}, classes {sorted(R)}, period {period(t, p)}")
