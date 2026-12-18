"""Task G: direct test over all seven families for n = 1 mod Naux (Naux = 4*lcm(1..40) without the aux primes)
   and prescribed classes modulo each aux prime.  usage: g.py B PER aux1,aux2,... "r1,r2;r1,r2;..." """
import random, math, subprocess, sys
from functools import reduce
from collections import Counter, defaultdict
from esid import vL
from esid7 import covers, residues
from lvl1seven import true_period
HERE = sys.path[0]
B, PER = int(sys.argv[1]), int(sys.argv[2])
AUX = [int(x) for x in sys.argv[3].split(',')]
CLS = [tuple(int(x) for x in s.split(',')) for s in sys.argv[4].split(';')]
random.seed(2027)
Naux = 4 * reduce(lambda a, b: a*b // math.gcd(a, b), range(1, 41))
for p in AUX:
    while Naux % p == 0: Naux //= p
K = {p: max(1, round(math.log(2e7) / math.log(p))) for p in AUX}
PK = [p**K[p] for p in AUX]; M = Naux * math.prod(PK)
def crt(rs, ms):
    x, m = 0, 1
    for r, mm in zip(rs, ms): x += m * ((r - x) * pow(m, -1, mm) % mm); m *= mm
    return x % m
def sample(cl):
    rs = [1] + [c + p * random.randrange(p**(K[p]-1)) for c, p in zip(cl, AUX)]
    return crt(rs, [Naux] + PK) + M * random.randrange(10**32 // M // 10, 10**32 // M)
ns = [sample(cl) for cl in CLS for _ in range(PER)]
assert all(n * B < 2**126 for n in ns)
inp = '\n'.join(map(str, ns)) + '\n'
hits = defaultdict(list)
for prog in ('e1', 'e7'):
    out = subprocess.run([HERE + '/' + prog, str(B)], input=inp, capture_output=True, text=True, check=True).stdout
    for line in out.split('\n'):
        if line: i, t, *p = line.split(); hits[int(i)].append((t, tuple(map(int, p))))
cache = {}
def classify(t, p):
    """restricted? and the aux-prime valuations of the true period"""
    if (t, p) not in cache:
        P0, R = residues(t, p); S = math.prod(q**vL(P0, q) for q in AUX); D0 = P0 // S
        Q = S * math.gcd(D0, Naux)
        res = all((r + Q) % P0 in R for r in R)
        q = true_period(P0, R) if res else None
        cache[(t, p)] = (res, tuple(vL(q, a) for a in AUX) if res else None)
    return cache[(t, p)]
print(f"B={B}, {PER} n per class, aux primes {AUX}, Naux={Naux}, n ~ 1e31")
summary = []
for ci, cl in enumerate(CLS):
    nres = 0; per = Counter(); bylev = Counter()
    for i in range(ci*PER, (ci+1)*PER):
        n = ns[i]; assert n % Naux == 1 and all(n % p == c for c, p in zip(cl, AUX))
        got = False; levs = set()
        for t, p in hits[i]:
            assert covers(t, p, n)
            res, v = classify(t, p)
            if res: got = True; per[(t, p, v)] += 1; levs.add(v)
        nres += got
        for v in levs: bylev[v] += 1
    univ = [(t, p, v) for (t, p, v), k in per.items() if k == PER]
    tag = ", ".join(f"{c} mod {p}" for c, p in zip(cl, AUX))
    print(f"\n[{tag}]: n with a restricted hit {nres}/{PER}; identities hitting every n: {univ[:6]}{' ...' if len(univ) > 6 else ''}")
    print(f"   n hit per period valuation {tuple(AUX)}: {dict(sorted(bylev.items()))}")
    print(f"   most frequent restricted identities: {per.most_common(8)}")
    summary.append((tag, nres, len(univ)))
print("\nsummary (classes, n with restricted hit, # identities hitting every n):")
for s in summary: print("  ", s)
