"""Task E with all seven families. Same n as e.py (same seed and sampler). Old four via e1, new three via e7."""
import random, math, subprocess, sys
from functools import reduce
from collections import Counter, defaultdict
from esid import mod_class, vL
from esid7 import covers, residues, period
HERE = sys.path[0]; L = 11
B = int(sys.argv[1]); PER = int(sys.argv[2])
random.seed(7)
N = 4 * reduce(lambda a, b: a*b // math.gcd(a, b), range(1, 41))
while N % L == 0: N //= L
M7 = N * L**7
def sample(c):
    a = c + L * random.randrange(L**6)
    base = (a * N * pow(N, -1, L**7) + L**7 * pow(L**7, -1, N)) % M7
    return base + M7 * random.randrange(10**7, 10**8)
classes = [2, 6, 7, 8, 10, 1, 3, 4, 5, 9]
ns = [sample(c) for c in classes for _ in range(PER)]
inp = '\n'.join(map(str, ns)) + '\n'
hits = defaultdict(list)
for prog in ('e1', 'e7'):
    out = subprocess.run([HERE + '/' + prog, str(B)], input=inp, capture_output=True, text=True, check=True).stdout
    for line in out.split('\n'):
        if line: i, t, *p = line.split(); hits[int(i)].append((t, tuple(map(int, p))))
Nodd = N
cache = {}
def classify(t, p):
    """(restricted?, v11 of the true period)"""
    if (t, p) not in cache:
        P0, R = residues(t, p); k = vL(P0, L); D0 = P0 // L**k
        Q = L**k * math.gcd(D0, N)            # restricted <=> true period divides Q <=> R invariant under +Q
        res = all((r + Q) % P0 in R for r in R)
        cache[(t, p)] = (res, vL(period(t, p), L) if res else None)
    return cache[(t, p)]
print(f"B={B}, {PER} n per class, N={N}")
problems = []
for ci, c in enumerate(classes):
    nres = 0; per = Counter(); newfam = Counter()
    for i in range(ci*PER, (ci+1)*PER):
        n = ns[i]; got = False
        for t, p in hits[i]:
            if not covers(t, p, n): problems.append((t, p, n)); continue
            res, k = classify(t, p)
            if res:
                got = True; per[(t, p, k)] += 1
                if t in ('T1b', 'T1c', 'T2b'): newfam[k] += 1
        nres += got
    qr = "residue" if pow(c, 5, 11) == 1 else "non-residue"
    print(f"\nclass {c} ({qr}): n with a restricted hit {nres}/{PER}; restricted hits from the 3 added families by v11(period): {dict(newfam)}")
    lv = sorted(per.items(), key=lambda kv: (kv[0][2], -kv[1]))
    print(f"  restricted hits (family, params, v11(period)) -> count: {lv}")
print("\nproblems:", problems[:10] if problems else "none")
