"""Level-1 table over all seven families.  Old four: lvl1exact.level1 (complete).  New three, by reduction:
   T2b (a,c,d), L | f=4acd-1  <=> II-2 (a,d,e=f) with L | e: same compatibility conditions, same class -4a^2 d mod L -> nothing new.
   T1b (a,c,f), L | ac        <=> II-1 (a,c,f): same conditions (f | a+c, f = -1 mod 4ac/L), class -f mod L -> nothing new.
   T1c (c,d,f), L | cd        <=> II-2 (c,d,f) with L | c or d: same conditions, class -f mod L -> nothing new.
   T1b (a,c,f), L | f=L f'    new: f' | a+c, L f' = -1 mod 4ac; class -c/a mod L.
   T1c (c,d,f), L | f=L f'    new: f' | 4c^2 d+1, L f' = -1 mod 4cd (the II-2 'L|e' conditions); classes n^2 = -4c^2 d mod L.
   Every candidate is re-checked from the definitions (residues + true period)."""
import sys, math
from esid import vL
from esid7 import residues, covers
from lvl1exact import level1, candidates, divisors, isqr

def true_period(P0, R):
    q = P0
    for p in [p for p in range(2, P0 + 1) if P0 % p == 0 and all(p % r for r in range(2, int(p**.5) + 1))] if P0 < 10**5 else factor_primes(P0):
        while q % p == 0 and all((r + q // p) % P0 in R for r in R): q //= p
    return q

def factor_primes(m):
    ps = []; p = 2
    while p * p <= m:
        if m % p == 0: ps.append(p)
        while m % p == 0: m //= p
        p += 1
    return ps + ([m] if m > 1 else [])

def compat_classes(t, p, L):
    """classes mod L covered at level 1 inside n = 1 mod (non-L part of the true period), from the definitions"""
    P0, R = residues(t, p)
    if not R: return set()
    q = true_period(P0, R)
    if vL(q, L) != 1: return set()
    D = q // L
    return {r % L for r in R if r % D == 1 % D}

def new_candidates(L):
    C = set()
    # T1b, L | f: f' | a+c, L f' + 1 = 4acs.  m = min(a,c): m*s <= L/2+1, other <= L(1+4m^2 s)/(4ms)+1
    for m in range(1, L//2 + 3):
        for s in range(1, (L//2 + 2)//m + 2):
            for o in range(m, (L*(1 + 4*m*m*s) + 1)//(4*m*s) + 2):
                if (4*m*o*s - 1) % L == 0:
                    f1 = (4*m*o*s - 1)//L
                    if f1 >= 1 and (m + o) % f1 == 0: C |= {('T1b', (m, o, L*f1)), ('T1b', (o, m, L*f1))}
    # T1c, L | f: from the II-2 'L|e' solutions (a,d,e) -> (c,d,f) = (a,d,e)
    for t, (a, d, e) in candidates(L):
        if t == 'II2' and e % L == 0: C.add(('T1c', (a, d, e)))
    return C

if __name__ == '__main__':
    if 'brute' in sys.argv:   # check the new generators against a brute-force scan over small parameters
        B = int(sys.argv[2])
        for L in (11, 13, 17, 19):
            gen = {}
            for t, p in new_candidates(L):
                cl = compat_classes(t, p, L)
                if cl: gen[(t, p)] = cl
            br = {}
            for x in range(1, B + 1):
                for y in range(1, B//x + 1):
                    for z in range(1, B//(x*y) + 1):
                        for t in ('T1b', 'T1c'):
                            if t == 'T1c' and (x*y) % L == 0: continue      # L | cd case: equivalent to II-2 (claimed)
                            if t == 'T1b' and (x*y) % L == 0: continue      # L | ac case: equivalent to II-1 (claimed)
                            cl = compat_classes(t, (x, y, z), L)
                            if cl: br[(t, (x, y, z))] = cl
            small = {k: v for k, v in gen.items() if k[1][0]*k[1][1]*k[1][2] <= B}
            print(f"L={L}: brute (product<={B}) {len(br)} level-1 T1b/T1c identities with L|f; generator gives {len(small)} of them; equal: {br == small}")
            # claimed equivalences, checked on the brute range
            for x in range(1, B + 1):
                for y in range(1, B//x + 1):
                    if (x*y) % L: continue
                    for z in range(1, B//(x*y) + 1):
                        c1 = compat_classes('T1b', (x, y, z), L); c2 = compat_classes('II1', (x, y, z), L)
                        c3 = compat_classes('T1c', (x, y, z), L); c4 = compat_classes('II2', (x, y, z), L)
                        assert c1 == c2 and c3 == c4, (L, x, y, z, c1, c2, c3, c4)
            print(f"   T1b(L|ac) == II-1 and T1c(L|cd) == II-2 classes on the brute range: ok")
    else:
        LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 100
        primes = [p for p in range(3, LMAX) if all(p % q for q in range(2, int(p**.5) + 1))]
        allcov = []
        for L in primes:
            old = set(level1(L).values())
            newc = {}
            for t, p in new_candidates(L):
                for r in compat_classes(t, p, L): newc.setdefault(r, (t, p))
            nr = [r for r in range(1, L) if not isqr(r, L)]
            U = old | set(newc)
            bad = sorted(r for r in U if r == 0 or isqr(r, L))
            added = sorted(set(newc) - old)
            missing = [r for r in nr if r not in U]
            if not missing: allcov.append(L)
            print(f"L={L}: four-family union {len(old & set(nr))}/{len(nr)}; added by T1b/T1c (L|f): {[(r, newc[r]) for r in added]}; "
                  f"seven-family union {len(U & set(nr))}/{len(nr)}" + ("  ALL" if not missing else f"; missing {missing}")
                  + (f"  RESIDUE/0 COVERED {bad}" if bad else ""))
        print("\nL <", LMAX, "with every non-residue covered at level 1 (seven families):", allcov)
