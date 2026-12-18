"""Task G2: all identities (seven families) whose true period is 11^i 13^j D with i, j <= 1 and D coprime to 143,
   compatible with n = 1 (mod D); which pairs (n mod 11, n mod 13) do they cover?
   Generators for a squarefree L split over the parameters (A*B = L etc.; a = A a', ... with a', ... coprime to L):
   GA  I-1/II-1 (a,b,e), T1b(F=1):  e = 4a'b's-1 | Aa'+Bb'.   m = min(a',b'): m s <= (A+B+1)/4, e | 4A m^2 s + B (a'=m)
   GB  I-2/II-2(E=1), T1c(F=1) (a,d,e): e = 4a'd's-1 | 4a^2 d+1.   a'(4d'sq - K) = s+q, K = A^2 Dd
   GC  II-2(E>1), T1c(F>1), T2b:  e = E e', E e' = 4a'd's-1, e' | 4a^2 d+1.   s(4a'd't - E) = K a' + t, K = E A^2 Dd
   GD  T1b(F>1) (a,c,f): F f' = 4a'c's-1, f' | Aa'+Cc'.   m = min(a',c'): m s <= (F(A+C)+1)/4, f' | 4FA m^2 s + CF (a'=m)
   Every candidate is checked from the definitions (covered residues, true period)."""
import sys, math, itertools
from esid import vL
from esid7 import residues, covers
from lvl1seven import true_period
from lvl1exact import divisors

def splits(L, parts):
    ps = [p for p in range(2, L + 1) if L % p == 0 and all(p % r for r in range(2, int(p**.5) + 1))]
    for assign in itertools.product(range(parts), repeat=len(ps)):
        out = [1] * parts
        for p, k in zip(ps, assign): out[k] *= p
        yield tuple(out)

def candidates(L):
    C = set()
    for A, Bb in splits(L, 2):                                            # GA
        for s in range(1, (A + Bb + 1)//4 + 2):
            for m in range(1, (A + Bb + 1)//(4*s) + 2):
                for X, Y, swap in ((A, Bb, False), (Bb, A, True)):        # the min variable carries X
                    for e in divisors(4*X*m*m*s + Y):
                        if (e + 1) % (4*m*s) == 0:
                            o = (e + 1)//(4*m*s)
                            a1, b1 = (o, m) if swap else (m, o)
                            a, b = A*a1, Bb*b1
                            for t in ('I1', 'II1'): C |= {(t, (a, b, e)), (t, (b, a, e))}
                            C |= {('T1b', (a, b, e)), ('T1b', (b, a, e))}
    for A, Dd in splits(L, 2):                                            # GB
        K = A*A*Dd; s = 1
        while (4*s - 1)*3 <= 4*K + 1:
            q = 1
            while (4*s - 1)*(4*q - 1) <= 4*K + 1:
                d1 = 1
                while 4*d1*s*q - K <= s + q:
                    den = 4*d1*s*q - K
                    if den > 0 and (s + q) % den == 0:
                        a1 = (s + q)//den; a, d = A*a1, Dd*d1; e = 4*a1*d1*s - 1
                        C |= {('I2', (a, d, e)), ('II2', (a, d, e)), ('T1c', (a, d, e))}
                        if (e + 1) % (4*a*d) == 0: C.add(('T2b', (a, (e + 1)//(4*a*d), d)))
                    d1 += 1
                q += 1
            s += 1
    for A, Dd, E in splits(L, 3):                                         # GC
        if E == 1: continue
        K = E*A*A*Dd
        for d1 in range(1, (K + E + 1)//4 + 2):
            for t in range(1, (K + E)//(4*d1 - 1) + 2):
                for a1 in range(1, t + (K*E + E)//(4*d1*t) + 3):
                    den = 4*a1*d1*t - E
                    if den > 0 and (K*a1 + t) % den == 0:
                        s = (K*a1 + t)//den
                        if (4*a1*d1*s - 1) % E: continue
                        a, d, e = A*a1, Dd*d1, 4*a1*d1*s - 1
                        C |= {('II2', (a, d, e)), ('T1c', (a, d, e))}
                        if (e + 1) % (4*a*d) == 0: C.add(('T2b', (a, (e + 1)//(4*a*d), d)))
    for A, Cc, F in splits(L, 3):                                         # GD
        if F == 1: continue
        for s in range(1, (F*(A + Cc) + 1)//4 + 2):
            for m in range(1, (F*(A + Cc) + 1)//(4*s) + 2):
                for X, Y, swap in ((A, Cc, False), (Cc, A, True)):
                    for f1 in divisors(4*F*X*m*m*s + Y*F):
                        if (F*f1 + 1) % (4*m*s) == 0:
                            o = (F*f1 + 1)//(4*m*s)
                            a1, c1 = (o, m) if swap else (m, o)
                            C.add(('T1b', (A*a1, Cc*c1, F*f1)))
    return C

def covered_pairs(t, p, P):
    """pairs/levels covered inside n = 1 mod D, from the definitions; P = primes treated as 'aux'"""
    P0, R = residues(t, p)
    if not R: return None
    q = true_period(P0, R); v = tuple(vL(q, r) for r in P)
    S = math.prod(r**k for r, k in zip(P, v)); D = q // S
    cls = {tuple(x % r for r in P) for x in R if x % D == 1 % D}
    return v, cls

if __name__ == '__main__':
    P = (11, 13)
    table = {}          # (i,j) -> {pair-or-partial: example}
    for L in (11, 13, 143):
        for t, p in candidates(L):
            res = covered_pairs(t, p, P)
            if not res: continue
            v, cls = res
            if not cls or max(v) > 1 or v == (0, 0): continue
            for c in cls: table.setdefault(v, {}).setdefault(c if v == (1, 1) else (c[0] if v == (1, 0) else c[1]), (t, p))
    if 'check' in sys.argv:   # brute force over small parameter products, all seven families
        Bp = int(sys.argv[2]); brute = {}
        for x in range(1, Bp + 1):
            for y in range(1, Bp//x + 1):
                for z in range(1, Bp//(x*y) + 1):
                    for t in ('I1', 'I2', 'II1', 'II2', 'T1b', 'T1c', 'T2b'):
                        res = covered_pairs(t, (x, y, z), P)
                        if not res: continue
                        v, cls = res
                        if not cls or max(v) > 1 or v == (0, 0): continue
                        for c in cls: brute.setdefault(v, set()).add(c if v == (1, 1) else (c[0] if v == (1, 0) else c[1]))
        print(f"brute force (product <= {Bp}) classes per level: { {k: sorted(s) for k, s in brute.items()} }")
        print("all brute-force classes produced by the generators:", all(s <= set(table.get(k, {})) for k, s in brute.items()))
    for v in ((1, 0), (0, 1)):
        print(f"level {v}: classes covered (no condition on the other prime): {sorted(table.get(v, {}))}")
    pairs = table.get((1, 1), {})
    print(f"level (1,1): {len(pairs)} pairs covered")
    nr11 = [r for r in range(1, 11) if pow(r, 5, 11) != 1]
    for r in nr11:
        cov = [c for c in range(13) if (r, c) in pairs or r in table.get((1, 0), {}) or c in table.get((0, 1), {})]
        unc = [c for c in range(1, 13) if c not in cov]
        print(f"  n = {r} mod 11: c mod 13 covered by an identity with i,j <= 1: {cov}; NOT covered: {unc}")
        for c in cov:
            ex = pairs.get((r, c)) or table.get((1, 0), {}).get(r) or table.get((0, 1), {}).get(c)
            print(f"      c={c}: {ex}")
