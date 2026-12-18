import random, math, subprocess, sys
from functools import reduce
from collections import Counter, defaultdict
from esid import covers, mod_class, vL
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
assert all(n % N == 1 and n * B < 2**126 for n in ns)
out = subprocess.run([HERE + '/e1', str(B)], input='\n'.join(map(str, ns)) + '\n', capture_output=True, text=True, check=True).stdout
hits = defaultdict(list)
for line in out.split('\n'):
    if line:
        i, t, *p = line.split(); hits[int(i)].append((t, tuple(map(int, p))))
print(f"B={B} (product of the three fixed parameters), {PER} n per class, N={N}, n ~ 1e30")
problems = []
for ci, c in enumerate(classes):
    nres = 0; per = Counter(); unres = Counter(); nany = 0
    for i in range(ci*PER, (ci+1)*PER):
        n = ns[i]; got = False; nany += bool(hits[i])
        for t, p in hits[i]:
            if not covers(t, p, n): problems.append(('python disagrees', t, p, n))
            mc = mod_class(t, p)
            if mc is None or (n - mc[1]) % mc[0]: problems.append(('class formula', t, p, n)); continue
            M = mc[0]; k = vL(M, L); D = M // L**k
            if N % D == 0: got = True; per[(t, p, k)] += 1
            else: unres[k] += 1
        nres += got
    qr = "residue" if pow(c, 5, 11) == 1 else "non-residue"
    print(f"\nclass {c} ({qr}): n with any hit {nany}/{PER}; n with a restricted hit {nres}/{PER}")
    print(f"  restricted hits (type, params, v11(M)) -> count: {sorted(per.items(), key=lambda kv: (kv[0][2], -kv[1]))}")
    print(f"  unrestricted hits by v11(M): {dict(sorted(unres.items()))}")
print("\nproblems:", problems[:10] if problems else "none")
