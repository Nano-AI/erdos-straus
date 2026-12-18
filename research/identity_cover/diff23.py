import math, sys
from esid import mod_class, vL
from lvl1exact import level1
L = int(sys.argv[1]); B = int(sys.argv[2])
ex = set(level1(L)); br = set()
for a in range(1, B+1):
    for x in range(1, B//a + 1):
        for e in range(1, B//(a*x) + 1):
            for t in ('I1', 'I2', 'II1', 'II2'):
                mc = mod_class(t, (a, x, e))
                if mc and vL(mc[0], L) == 1 and mc[0] // math.gcd(mc[0], (mc[1]-1) % mc[0]) == L: br.add((t, (a, x, e)))
print("brute not in exact:", sorted(br - ex)[:30], len(br - ex))
print("exact (product<=B) not in brute:", sorted(p for p in ex - br if p[1][0]*p[1][1]*p[1][2] <= B))
