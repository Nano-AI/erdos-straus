"""Calibration against Salez: n = 1 mod 24, n = 4 mod 5, n = 2 or 6 mod 11 (the classes 24, 39 mod 55); otherwise random.
   Which identities (all seven families, product of fixed parameters <= B) with true period dividing 1320 hit them?"""
import random, subprocess, sys
from collections import Counter, defaultdict
from esid7 import covers, residues
from lvl1seven import true_period
HERE = sys.path[0]; B = int(sys.argv[1]); PER = 100
random.seed(11)
groups = {}
R55 = tuple(map(int, sys.argv[2:])) or (24, 39)
for r55 in R55:
    c = next(x for x in range(1320) if x % 24 == 1 and x % 55 == r55)
    groups[r55] = (c, [c + 1320 * random.randrange(10**26, 10**27) for _ in range(PER)])
ns = sum((groups[r][1] for r in R55), [])
inp = '\n'.join(map(str, ns)) + '\n'
hits = defaultdict(list)
for prog in ('e1', 'e7'):
    out = subprocess.run([HERE + '/' + prog, str(B)], input=inp, capture_output=True, text=True, check=True).stdout
    for line in out.split('\n'):
        if line: i, t, *p = line.split(); hits[int(i)].append((t, tuple(map(int, p))))
per_cache = {}
def per(t, p):
    if (t, p) not in per_cache:
        P0, R = residues(t, p); per_cache[(t, p)] = (true_period(P0, R), R, P0)
    return per_cache[(t, p)]
for gi, r55 in enumerate(R55):
    c = groups[r55][0]; cnt = Counter()
    for i in range(gi*PER, (gi+1)*PER):
        assert ns[i] % 1320 == c
        for t, p in hits[i]:
            assert covers(t, p, ns[i])
            q = per(t, p)[0]
            if 1320 % q == 0: cnt[(t, p, q)] += 1
    print(f"class n = {c} mod 1320 (n = 1 mod 24, {r55} mod 55): identities with period | 1320 and their hit counts out of {PER}:")
    for (t, p, q), k in sorted(cnt.items(), key=lambda kv: -kv[1]): print(f"   {t} {p}: period {q}, hits {k}")
