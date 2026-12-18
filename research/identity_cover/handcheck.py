"""Hand check of the first-level Type II identities found for classes 2 and 6 mod 11."""
import math
from fractions import Fraction as F
from functools import reduce
N = 4 * reduce(lambda a, b: a*b // math.gcd(a, b), range(1, 41))
while N % 11 == 0: N //= 11
for (a, d, e), r in [((4, 1, 143), 2), ((9, 1, 143), 6)]:
    M = 4*a*d*e; c = (-4*a*a*d - e) % M
    print(f"II-2 (a,d,e)=({a},{d},{e}): modulus {M} = {M//11}*11, class n = {c} mod {M}; "
          f"c mod 4={c%4}, mod {M//11}: {c % (M//11)}, mod 11: {c%11}; N % {M//11} = {N % (M//11)}")
    found = 0; n = 1
    while found < 2:
        n += N
        if n % 11 != r: continue
        b = (n + e) // (4*a*d); assert (n + e) % (4*a*d) == 0 and (a + b) % e == 0
        cc = (a + b) // e; x, y, z = a*b*d, n*a*d*cc, n*b*d*cc
        assert 4*a*b*d == n + e and F(1, x) + F(1, y) + F(1, z) == F(4, n)
        print(f"  n={n} (n mod N = {n % N}, n mod 11 = {n % 11}): b={b}, c={cc}, 4/n = 1/{x} + 1/{y} + 1/{z}  [verified exactly]")
        found += 1
