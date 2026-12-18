"""Exact level-1 identity sets for the four Elsholtz-Tao types, from the reductions (generators below), each candidate
re-checked by the generic compatibility test.  Compatible at level 1 for L  <=>  v_L(M)=1 and M/gcd(M,c-1) = L."""
import sys, math
from esid import mod_class, covers, vL

def divisors(m):
    out = []
    for d in range(1, int(math.isqrt(m)) + 1):
        if m % d == 0: out += [d, m // d]
    return set(out)

def candidates(L):
    C = set()
    # G1: I-1 / II-1, L || b, b = L b'.  e = -1 mod 4ab', e | a+Lb'  =>  a <= (L+1)/3, b' <= a + (L+1)/4
    for a in range(1, (L+1)//3 + 2):
        for b1 in range(1, a + (L+1)//4 + 3):
            for e in divisors(a + L*b1):
                if (e + 1) % (4*a*b1) == 0:
                    for t in ('I1', 'II1'): C |= {(t, (a, L*b1, e)), (t, (L*b1, a, e))}
    # G2: I-2 / II-2, L || d, d = L d'.  e = 4ad's-1 | 4a^2 L d'+1  =>  a(4d'sq - L) = s+q
    # G3: I-2 / II-2, L || a, a = L a'.  e = 4a'ds-1 | 4L^2 a'^2 d+1 =>  a'(4dsq - L^2) = s+q
    for K, which in ((L, 'd'), (L*L, 'a')):
        s = 1
        while (4*s - 1)*3 <= 4*K + 1:
            q = 1
            while (4*s - 1)*(4*q - 1) <= 4*K + 1:
                d = 1
                while 4*d*s*q - K <= s + q:
                    den = 4*d*s*q - K
                    if den > 0 and (s + q) % den == 0:
                        u = (s + q) // den                       # a (G2) or a' (G3)
                        if which == 'd': a, dd = u, L*d; e = 4*a*d*s - 1
                        else:            a, dd = L*u, d; e = 4*u*d*s - 1
                        for t in ('I2', 'II2'): C.add((t, (a, dd, e)))
                    d += 1
                q += 1
            s += 1
    # G4: II-2, L || e, e = L e'.  e' | 4a^2 d+1, L e' = -1 mod 4ad  =>  a(4dts - L) = t + sL
    for d in range(1, L + 2):
        for t in range(1, L + 2):
            smax = (4*d*t*t + L*L + L) // (4*d*t) + 2
            for s in range(1, smax + 1):
                den = 4*d*t*s - L
                if den > 0 and (t + s*L) % den == 0:
                    a = (t + s*L) // den
                    if (4*a*d*s - 1) % L == 0: C.add(('II2', (a, d, (4*a*d*s - 1))))
    return C

def level1(L):
    out = {}
    for t, p in candidates(L):
        mc = mod_class(t, p)
        if mc is None: continue
        M, c = mc
        if vL(M, L) == 1 and M // math.gcd(M, (c - 1) % M) == L:
            n = c + M * 10**6; assert covers(t, p, n) and not covers(t, p, n + 1)
            out[(t, p)] = c % L
    return out

def isqr(r, L): return pow(r, (L-1)//2, L) == 1

if __name__ == '__main__':
    LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    primes = [p for p in range(3, LMAX) if all(p % q for q in range(2, int(p**.5) + 1))]
    allcov = []
    for L in primes:
        S = level1(L); by = {t: sorted({c for (tt, _), c in S.items() if tt == t}) for t in ('I1', 'I2', 'II1', 'II2')}
        U = sorted(set(S.values())); nr = [r for r in range(1, L) if not isqr(r, L)]
        bad = [r for r in U if r == 0 or isqr(r, L)]
        cnt = {t: sum(1 for (tt, _) in S if tt == t) for t in by}
        maxprod = max((p[0]*p[1]*p[2] for _, p in S), default=0)
        missing = [r for r in nr if r not in U]
        if not missing: allcov.append(L)
        print(f"L={L}: I1={by['I1']} I2={by['I2']} II1={by['II1']} II2={by['II2']}")
        print(f"   union covers {len(set(U)&set(nr))}/{len(nr)} non-residues{'  ALL' if not missing else '; missing ' + str(missing)}"
              f"{'  RESIDUE/0 COVERED: ' + str(bad) if bad else ''}; identities per type {cnt}; largest parameter product {maxprod}")
    print("\nL < %d with every non-residue class covered at level 1:" % LMAX, allcov)
