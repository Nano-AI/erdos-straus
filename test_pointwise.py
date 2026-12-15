"""Independent checks of the elementary difference method."""
from itertools import product
from math import gcd, isqrt
import unittest

import pointwise as pw


def direct(m, n, terms=3, lower=1):
    """Brute force via order and the positive remainder. No factorization."""
    if terms == 1:
        t, rem = divmod(n, m)
        if not rem and lower <= t:
            yield (t,)
        return
    for x in range(max(lower, n//m+1), terms*n//m+1):
        for tail in direct(m*x-n, n*x, terms-1, x):
            yield (x, *tail)


class Pointwise(unittest.TestCase):
    def test_floor_sum(self):
        for length, modulus, slope, offset in product(
                range(10), range(1, 11), range(-9, 10), range(-8, 9)):
            exact = sum((slope*i+offset)//modulus for i in range(length))
            self.assertEqual(pw.floor_sum(length, slope, offset, modulus), exact)

    def test_rectangles(self):
        for a, b, modulus in product(range(-7, 9), range(-6, 5), range(1, 11)):
            for left, right, bottom, top in [(-6, 3, -5, 7), (2, 2, -1, 15),
                                              (4, 3, 2, 8), (1, 7, 3, 2), (5, 18, 8, 8)]:
                brute = [(i, t) for i in range(left, right+1) for t in range(bottom, top+1)
                         if (a*i+b-t) % modulus == 0]
                args = left, right, bottom, top, a, b, modulus
                self.assertEqual(pw.rectangle_count(*args), len(brute))
                self.assertEqual(list(pw.rectangle(*args)), brute)

    def test_wide_sparse_rectangle(self):
        modulus = 10**65 + 77
        self.assertEqual(list(pw.rectangle(1, modulus-1, 0, 0, -1, 2026, modulus)),
                         [(2026, 0)])

    def test_cutoffs(self):
        for m, n in product(range(1, 30), [1, 2, 7, 60, 1009, 10**80+11]):
            square, cube, fifth = pw.cutoffs(m, n)
            self.assertLessEqual(m*(square-1)**2, 32*n)
            self.assertLess(32*n, m*square**2)
            for r, target, scale, exponent in [
                    (cube, 12*n**2, m**3, 3), (fifth, 36*n**3, m**4, 5)]:
                self.assertLess(scale*(r-1)**exponent, target)
                self.assertLessEqual(target, scale*r**exponent)

    def test_all_triples_and_scaling(self):
        for n in range(1, 19):
            expected = []
            for m in range(1, 3*n+2):
                rows = list(direct(m, n))
                self.assertEqual(pw.triples(m,n), rows, (m,n))
                expected.extend((m, t) for t in rows)
            self.assertEqual(sorted(pw.all_numerators(n)), expected, n)

    def test_extended_examples(self):
        for m, n in [(1, 35), (3, 49), (4, 97), (4, 121), (8, 242),
                     (8, 256), (17, 60), (31, 30), (72, 24)]:
            self.assertEqual(pw.triples(m,n), list(direct(m,n)), (m,n))
        from search import solutions_at
        n = 1201
        reference = sorted((x,y,z) for x in range(n//4+1, 3*n//4+1)
                           for y,z,_,_ in solutions_at(n,x))
        self.assertEqual(pw.triples(4,n), reference)
        self.assertEqual(len(reference), 11)

    def test_zero_difference_before_exclusion(self):
        # At 1/35 these distinct solutions share a=5. Their normalized
        # difference is (1,-1). The second has z >= m*a*q.
        p = 7, 5, 7
        rows = [pw.recover(1, p, 5, y, z) for y, z in [(58,3), (53,8)]]
        self.assertEqual([pw._triple(1, 35, p, row) for row in rows],
                         [(50,182,325), (75,84,300)])
        self.assertEqual(gcd(p[1],p[2])*p[2] - gcd(p[0],p[1])*p[0], 0)
        self.assertGreaterEqual(8, 5*gcd(p[0],p[1]))

    def test_genuine_large_solution(self):
        n, a = 262627071137, 20457
        pattern = n, n, 1
        r = min(pw.cutoffs(4,n))
        self.assertEqual(r, 1449489)
        pairs = list(pw.relaxed_indices(4, pattern, r, a, 2**23))
        # Check independently by a linear scan of i, without any floor sums.
        expected = []
        for i in range(71, 1767):
            t = (5318*i+5891) % a
            if 103 <= t <= 204:
                expected.append((8299+81828*t, 58519+81828*i))
        self.assertEqual(pairs, expected)
        self.assertEqual(len(pairs), 9)
        recovered = [(y,z,row) for y,z in pairs
                     if (row := pw.recover(4,pattern,a,y,z)) is not None]
        self.assertEqual(recovered, [(8518411,5950135,(a,902931109,106,30279))])
        y, z, (_,b,c,d) = recovered[0]
        self.assertGreater(min(y,z), 4*r)
        self.assertGreater(min(a*c,b*c,c*d), r)
        x1, x2, x3 = pw._triple(4, n, pattern, (a,b,c,d))
        self.assertTrue(0 < x1 < x2 < x3)
        self.assertEqual(4*x1*x2*x3, n*(x1*x2+x2*x3+x1*x3))

    def test_longer_sums(self):
        for k,m,n in [(4, 4, 1), (4, 2, 1), (4, 3, 2), (4, 5, 3),
                      (5, 5, 1), (5, 4, 1), (5, 3, 1)]:
            self.assertEqual(list(pw.unit_sums(m,n,k)), list(direct(m,n,k)))

    def test_invalid_input(self):
        for fn, args in [(pw.triples, (0,1)), (pw.triples, (1,0)),
                         (pw.floor_sum, (-1,1,1,2)), (pw.floor_sum, (0,1,1,0))]:
            with self.assertRaises(ValueError):
                fn(*args)


if __name__ == "__main__":
    unittest.main()
