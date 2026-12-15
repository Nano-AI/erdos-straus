"""Exact, small checks for the prime-counting and allocation arguments."""

from itertools import product
from math import gcd, isqrt, prod
import unittest

from research.products import square_step
from search import solutions_at


def divisors(n):
    return {d for t in range(1, isqrt(n)+1) if n % t == 0 for d in (t, n//t)}


def parameters(p):
    """Use only the two factor equations and the squarefree normalization."""
    for x in range(p//4+1, p):
        f = 4*x - p
        for a in divisors(x):
            for d in divisors(x//a):
                if any(d % (i*i) == 0 for i in range(2, isqrt(d)+1)):
                    continue
                c = x//(a*d)
                e, rem = divmod(4*a*a*d + 1, f)
                b = c*e - a
                if rem == 0 and a <= b:
                    yield (x, b*c*d, a*b*d), (a, b, c, d, e, f)


def multiply(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def projections(r, s, direct):
    """Earlier classes whose moduli use r, projected to modulo r."""
    if direct:
        for t in range(r, s, r):
            for d in divisors(t):
                for w in divisors(4*t*d+1):
                    yield -w % r
    else:
        for j in range(1, (4*s-1)//r+1):
            t, rem = divmod(r*j+1, 4)
            if not rem and t < s:
                for e in divisors(t*t):
                    yield -4*e % r


class PrimeCounts(unittest.TestCase):
    def test_type_I_bijection_and_two_multiple_classes(self):
        repeated = False
        for p in range(3, 501, 2):
            if len(divisors(p)) != 2:
                continue
            actual = {}
            for x in range(p//4+1, 3*p//4+1):
                for y, z, _, _ in solutions_at(p, x):
                    multiples = [v//p for v in (y, z) if v % p == 0]
                    self.assertIn(len(multiples), (1, 2))
                    for k in multiples:
                        self.assertEqual(4*k % p == 1, len(multiples) == 1)
                    if len(multiples) == 2:
                        continue
                    k, = multiples
                    other = z if y % p == 0 else y
                    h, rem = divmod(x*k, other)
                    self.assertEqual(rem, 0)
                    s = square_step(h)
                    a = h//s
                    c, d = x//s, s//a
                    e, f = (4*k-1)//p, 4*x-p
                    actual[x, other, k] = a, c*e-a, c, d, e, f
                    repeated |= x == other
            rows = list(parameters(p))
            self.assertEqual(len(rows), len(actual), p)
            self.assertEqual(dict(rows), actual, p)
        self.assertTrue(repeated)

    def test_surface_and_cut(self):
        for l in (3, 5, 7, 11, 13, 17, 19):
            squares = {i*i % l for i in range(l)}
            for d in range(1, l):
                surface = [(n, e, f) for n, e, f in product(range(l), repeat=3)
                           if (e*f-1-d*n*n) % l == 0]
                chi = 1 if -d % l in squares else -1
                self.assertEqual(len(surface), l*(l+chi))
                for slope in range(1, l):
                    hits = [n for n, _, f in surface if f == slope*n % l]
                    self.assertCountEqual(hits, range(1, l))

    def test_pair_matrices(self):
        for d in range(1, 17):
            points = [(n, f, (d*n, -(1+d*n*n)//f, d*f, -d*n))
                      for n in range(-6, 7) for f in divisors(1+d*n*n)]
            for (n, f, a), (m, h, b) in product(points, repeat=2):
                ab = multiply(a, b)
                gamma = tuple(-t//d for t in ab)
                self.assertEqual(tuple(-d*t for t in gamma), ab)
                u, v, w, z = gamma
                self.assertEqual(u*z - v*w, 1)
                self.assertEqual(multiply(a, gamma), b)
                self.assertEqual(multiply((z, -v, -w, u), a), b)
                self.assertEqual((u+z-2)*f*h, (f-h)**2 + d*(n*h-m*f)**2)
                self.assertEqual(u+z == 2, a == b)

    def test_fresh_coordinates(self):
        rows = []
        for r, a, b, w in ((3617, 1, 1, 7), (118369, 1, 2, 21), (141539, 1, 2, 23)):
            s = r*a*b
            self.assertGreater(r, 4*(w+1)*w*(4*a*b)**2)
            self.assertGreater(w, 4*(a*a*b)**2 + (a*b)**2)
            self.assertEqual((4*s*a+1) % w, 0)
            rows.append((r, s, -w % r))
        for r, a, b, u in ((3019, 2, 3, 5), (5897, 2, 3, 7), (22751, 2, 5, 9)):
            s, rem = divmod(r*u+1, 4)
            self.assertEqual((rem, s % (a*b)), (0, 0))
            self.assertGreater(r, 4*(a+b)*a*b*u*u)
            rows.append((r, s, -a*pow(b, -1, r) % r))
        for r, s, residue in rows:
            self.assertEqual(len(divisors(r)), 2)
            for earlier in (True, False):
                self.assertNotIn(residue, set(projections(r, s, earlier)), (r, s, earlier))

    def test_seven_factors(self):
        # All seven labels occur. D includes a repeated prime, h can be even.
        D, A, L, S, C, G = 4, 3, 5, 7, 11, 13
        T = D*A*L*S*C*G
        seen = set()
        for a, h in product((17, 19), (19, 23, 29, 46)):
            d = a*a*h
            H = A*C*C*G + 4*L*d
            if gcd(H, S) > 1:
                continue
            for w in sorted(divisors(H)):
                if gcd(w, T*d) > 1:
                    continue
                step = 4*a*h
                base = -S*w*pow(C*G, -1, step) % step
                B = next(b for b in range(base+step*10000, base+step*11000, step)
                         if gcd(b, T*w) == 1 and gcd(b*C*G+S*w, L) == 1)
                n = T*B
                X = (B*C*G+S*w)//4
                K = (A*C*X+B*L*d)//w
                x, y, z = D*A*L*S*X, D*B*L*G*K, D*A*C*G*X*K//d
                self.assertLess(x, z)
                self.assertLess(z, y)
                self.assertEqual(4*x*y*z, n*(x*y+x*z+y*z))
                self.assertEqual(4*x-n, D*A*L*S*S*w)
                gx, gy, gz = (gcd(n, j) for j in (x, y, z))
                common = gcd(gx, gy, gz)
                da, dl, dg = gcd(gx, gz), gcd(gx, gy), gcd(gy, gz)
                recovered = (common, da//common, dl//common, gx*common//(da*dl),
                             gy*common//(dl*dg), gz*common//(da*dg), dg//common)
                self.assertEqual(recovered, (D, A, L, S, B, C, G))
                self.assertEqual(prod(recovered), n)
                self.assertEqual((x//gx)*(y//gy), d*(z//gz))
                seen.add((d, w))
        self.assertGreater(len(seen), 6)
        self.assertTrue(any(d % 2 == 0 and w > 1 for d, w in seen))


if __name__ == "__main__":
    unittest.main()
