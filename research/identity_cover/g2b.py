"""For each pair (n mod 11, n mod 13), n mod 11 a non-residue: all identities with i,j <= 1 covering it (from g2 generators),
   and whether the part D of the period coprime to 143 divides N' = 4*lcm(1..40) without 11, 13."""
import math, sys, re
from functools import reduce
from g2 import candidates, covered_pairs
from lvl1seven import factor_primes, true_period
from esid7 import residues
P = (11, 13)
Np = 4 * reduce(lambda a, b: a*b // math.gcd(a, b), range(1, 41))
for p in P:
    while Np % p == 0: Np //= p
found = {}
allc = set()
for L in (11, 13, 143):
    for t, p in candidates(L):
        allc.add((t, p))
        res = covered_pairs(t, p, P)
        if not res: continue
        v, cls = res
        if not cls or max(v) > 1 or v == (0, 0): continue
        P0, R = residues(t, p); q = true_period(P0, R); D = q // math.prod(r**k for r, k in zip(P, v))
        for c in cls:
            for r11 in range(11):
                for r13 in range(13):
                    if (v[0] == 0 or r11 == c[0]) and (v[1] == 0 or r13 == c[1]):
                        found.setdefault((r11, r13), []).append((t, p, v, D, max(factor_primes(D), default=1), Np % D == 0))
for r in (2, 6):
    print(f"n = {r} mod 11:")
    for c in range(1, 13):
        L_ = found.get((r, c), [])
        ok = [x for x in L_ if x[5]]
        best = min(L_, key=lambda x: x[4]) if L_ else None
        print(f"  c={c:2d}: {len(L_)} identities with i,j<=1; with D | N': {len(ok)}"
              + (f" e.g. {ok[0][:3]}" if ok else (f"; smallest largest-prime-of-D {best[4]}: {best[:4]}" if best else "  <-- NONE AT ALL")))
# cross-check: every (1,1)/(1,0)/(0,1) identity seen in the G1 direct test is in the generated set
seen = set()
for line in open('g1.out'):
    for t, p, v in re.findall(r"\('(\w+)', \((\d+, \d+, \d+)\), \((\d, \d)\)\)", line):
        if v in ('1, 1', '1, 0', '0, 1'): seen.add((t, tuple(map(int, p.split(', ')))))
print(f"\nidentities with (i,j) in {{(1,1),(1,0),(0,1)}} seen in G1: {len(seen)}; missing from generated set: {sorted(seen - allc)}")
