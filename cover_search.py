"""Identities for the nested test whose modulus is L^e times a part on which n = 1.

Every such identity of the three types in research/nested.md ("Why the table of
identities stops at 7") comes from a solution of X*Y*Z - Y - Z = L^e with L not
dividing X, and covers the class 1 - X*Z modulo L^e:
   F1  (h,k)=(XY-1, XZ-1)            needs 4|X
   F2k (a,k)=(XZ-1, L^e X)           needs XY = 1 mod 4, XY>=5, XZ>=2
   F2a (a,k)=(L^e X, XZ-1)           needs 4|Z, XY>=2
   F3  (a,h)=(XZ-1, XY-1)            needs XY = 0 mod 4, Z = 3n mod 4, XZ>=2

Build the enumerator first:  cc -O2 -o cover_search cover_search.c
Usage:  python3 cover_search.py check     parametrisation against brute force
        python3 cover_search.py level1    classes covered at level 1, odd primes L < 200
        python3 cover_search.py measure   share of each uncovered class covered at all
                                          levels L^e <= 10^11, with a tail bound
                                          (L = 11, 13, 17, 19, 23)
"""
import subprocess, sys, math
from fractions import Fraction
from collections import defaultdict
HERE = sys.path[0]

def sols(n):
    out = subprocess.run([HERE + '/cover_search', str(n)], capture_output=True, text=True, check=True).stdout
    s = {tuple(map(int, l.split())) for l in out.split('\n') if l}
    m = n + 1; d = 1
    while d * d <= m:
        if m % d == 0: s |= {(1, d + 1, m // d + 1), (1, m // d + 1, d + 1)}
        d += 1
    for X, Y, Z in s: assert X*Y*Z == n + Y + Z
    return s

def brute_sols(n):
    return {((n+Y+Z)//(Y*Z), Y, Z) for Y in range(1, n+3) for Z in range(1, n+3)
            if (Y-1)*(Z-1) <= n+1 and (n+Y+Z) % (Y*Z) == 0}

def idents(X, Y, Z, L, e):
    """identities (type, params) given by one solution at level e"""
    n = L**e; out = []
    if X % L == 0: return out
    if X % 4 == 0: out.append(('F1', (X*Y-1, X*Z-1)))
    if (X*Y) % 4 == 1 and X*Y >= 5 and X*Z >= 2: out.append(('F2', (X*Z-1, n*X)))
    if Z % 4 == 0 and X*Y >= 2: out.append(('F2', (n*X, X*Z-1)))
    if (X*Y) % 4 == 0 and Z % 4 == (3*n) % 4 and X*Z >= 2: out.append(('F3', (X*Z-1, X*Y-1)))
    return out

def mod_class(typ, p):
    """modulus M and class c mod M straight from the definitions (n = 1 mod 4 case)"""
    if typ == 'F1': h, k = p; assert h % 4 == 3 and k % 4 == 3; M = h*k-1; return M, (-k) % M
    if typ == 'F2': a, k = p; assert k % 4 == 3; M = 4*a*k; return M, (3*a*k - k - a) % M
    a, h = p; assert h % 4 == 3; M = 4*(h*a-1); return M, (3*(h*a-1) - a) % M

def vL(m, L):
    e = 0
    while m % L == 0: m //= L; e += 1
    return e

def level_balls(L, e):
    """{(type, params): centre mod L^e}, every identity also checked forward against its definition"""
    res = {}
    for X, Y, Z in sols(L**e):
        for t, p in idents(X, Y, Z, L, e):
            M, c = mod_class(t, p); D = M // L**e
            assert vL(M, L) == e and c % D == 1 % D and c % L**e == (1 - X*Z) % L**e, (t, p)
            res[(t, p)] = (1 - X*Z) % L**e
    return res

def isqr(r, L): return pow(r, (L-1)//2, L) == 1
def primes(m): return [p for p in range(3, m) if all(p % q for q in range(2, int(p**.5)+1))]

def check():
    for n in list(range(1, 300)) + [1331, 2197]:
        assert sols(n) == brute_sols(n), n
    print("unified enumerator == brute force for n < 300, 11^3, 13^3")
    # reverse direction: every identity with parameter product <= B that is compatible with n = 1 mod D is produced
    B = 60000
    for L in (5, 11, 13):
        brute = defaultdict(set); zero = 0
        for x in range(1, B+1):
            for y in range(3, B//x + 1, 4):
                cands = [('F2', (x, y)), ('F3', (x, y))] + ([('F1', (x, y))] if x % 4 == 3 else [])
                for t, p in cands:
                    M, c = mod_class(t, p); e = vL(M, L); D = M // L**e
                    if c % D == 1 % D and (t != 'F3' or p[0]*p[1] > 1):
                        if c % L == 0:  # only covers n = 0 mod L; happens exactly when L | gcd(a,k) in F2
                            assert t == 'F2' and p[0] % L == 0 and p[1] % L == 0, (t, p); zero += 1
                        else: brute[e].add((t, p))
        assert not brute[0], sorted(brute[0])[:5]
        for e in range(1, 30):
            if L**e > 4*B*B: break
            mine = {tp for tp in level_balls(L, e) if tp[1][0]*tp[1][1] <= B}
            assert mine == brute[e], (L, e, sorted(mine ^ brute[e])[:5])
        print(f"L={L}: parametrisation == brute force over all identities with parameter product <= {B} "
              f"({sum(map(len, brute.values()))} compatible identities, levels {sorted(k for k in brute if brute[k])}; {zero} more cover only n=0 mod L, all F2 with L|gcd(a,k))")

if __name__ == '__main__':
    if 'check' in sys.argv: check()
    if 'level1' in sys.argv:
        print("=== Level 1, all types ===")
        for L in primes(200):
            b = level_balls(L, 1); by = defaultdict(set)
            for (t, p), c in b.items():
                by['F2k' if t == 'F2' and p[1] % L == 0 else 'F2a' if t == 'F2' else t].add(c)
            U = set().union(*by.values()) if by else set()
            nr = [r for r in range(1, L) if not isqr(r, L)]
            bad = sorted(r for r in U if r == 0 or isqr(r, L))
            print(f"L={L}: F1={sorted(by['F1'])} F2(L|k)={sorted(by['F2k'])} F2(L|a)={sorted(by['F2a'])} F3={sorted(by['F3'])} "
                  f"union={sorted(U)} nonres covered {len(U & set(nr))}/{len(nr)}" + (f" QR/0 EXCEPTION {bad}" if bad else ""))
            if L in (11, 13): print("   ", sorted(b.items()))
    if 'measure' in sys.argv:
        LIM = 10**11
        for L in [11, 13, 17, 19, 23]:
            l1 = set(level_balls(L, 1).values())
            targets = [r for r in range(1, L) if not isqr(r, L) and r not in l1]
            print(f"\nL={L}: non-residue classes with no level-1 identity of any type: {targets}")
            balls = defaultdict(set); cnt = {}; nsol = {}
            e = 1
            while L**e <= LIM:
                b = level_balls(L, e); cnt[e] = len(b); nsol[e] = len(sols(L**e))
                for c in b.values():
                    if c % L in targets: balls[c % L].add((e, c))
                E = e; e += 1
            print("  identities per level (all classes, all types):", cnt)
            print("  solutions of XYZ-Y-Z=L^e per level (no congruence filter):", nsol)
            # tail: per level, #balls <= #solutions <= 3*S(P) [X>=2] + tau(L^e+1) [X=1], S(P) <= P(1+ln P), tau(m) <= 2 sqrt(m)
            def f(e):
                P = (2*L**e + 2)**(2/3)
                return (3*P*(1 + math.log(P)) + 2*math.sqrt(L**e + 1)) * L**(-(e-1))
            A = lambda e: 3*(2*L**e + 2)**(2/3)*(1 + math.log((2*L**e + 2)**(2/3))) * L**(-(e-1))
            r = max(A(E+2)/A(E+1), L**-0.5)  # A's ratio decreases in e; sqrt part's ratio <= L^-1/2; ratio of sum <= max
            tail = f(E+1) / (1 - r)
            for r0 in targets:
                kept = []
                for e_, c in sorted(balls[r0]):
                    if not any(c % L**k == cc for k, cc in kept if k < e_): kept.append((e_, c))
                mu = sum(Fraction(1, L**(k-1)) for k, _ in kept)
                v = "PROVED <1" if float(mu) + tail < 1 else "numerical only"
                print(f"  rho0={r0}: E={E}, {len(kept)} maximal balls, levels {sorted({k for k,_ in kept})}, mu_E={mu} = {float(mu):.6g}, "
                      f"tail <= {tail:.4g}, sum {float(mu)+tail:.4g} -> {v}")
