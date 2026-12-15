"""Finite checks of the construction, the core comparison, and square examples."""
from fractions import Fraction
from math import gcd
import unittest

from pointwise import triples
from research.powers import Power, nonsquare_base, square_row, strip


def value(row):
    return sum(Fraction(1, x) for x in row)


class PowerConstruction(unittest.TestCase):
    def check_family(self, q, d):
        A, P = q.reduced()
        b = q.b
        D = b**d
        rows = list(q.at(d))
        expected = [k for k in range(1, D+2)
                    if P % (b*D) == 0 and (D+1) % k == 0 and (P+k) % A == 0]
        self.assertEqual([k for k, _ in rows], expected)
        self.assertEqual(len({w for _, row in rows for w in row}), 3*len(rows))
        for k, row in rows:
            x, y, z = row
            self.assertTrue(0 < x < y < z)
            self.assertEqual(value(row), Fraction(q.m, q.target))
            self.assertEqual(gcd(q.base, x), 1)
            self.assertEqual(A*x-P, k)
            self.assertEqual(z, D*y)
            if q.target < 150:
                self.assertIn(row, triples(q.m, q.target))

    def test_divisors(self):
        for base in [2, 3, 4, 5, 6, 8, 9, 16, 36]:
            for m in [1, 4, 5, 6, 12, 37]:
                for n in [1, 2, 4]:
                    for R in [1, 3, 5]:
                        for d in range(1, 4):
                            self.check_family(Power(m, base, n, R), d)

    def test_seed(self):
        self.assertEqual(nonsquare_base(2**12), (8, 4))
        self.assertEqual(nonsquare_base(36), (6, 2))
        self.assertEqual(Power(4, 2521, 6).seed(), (11, 5))
        for m, base, R in [(6, 64, 1), (4, 2521, 1), (10, 9, 3), (12, 36, 7),
                           (24, 8, 17), (13, 10, 5), (45, 12, 75)]:
            q = Power(m, base, 50, R)
            A, P = q.reduced()
            r, d = q.seed()
            self.assertEqual(pow(q.b, d, r), r-1)
            self.assertEqual((P+r) % A, 0)
            result = list(q.at(d, [0, -r, r, r, q.b**d+2]))
            self.assertEqual(len(result), 1)
            self.assertEqual(value(result[0][1]), Fraction(m, q.target))

    def test_examples(self):
        self.assertEqual(list(Power(4, 5, 2).at(1)), [(3, (7, 70, 350))])
        self.assertEqual(len(list(Power(4, 5, 10).at(9))), 8)
        self.assertEqual(list(Power(12, 36, 4, 7).at(2)), [
            (1, (979777, 986627600784, 35518593628224)),
            (37, (979813, 26666590608, 959997261888)),
        ])

    def test_simultaneous_cores(self):
        # A fixed modulus 5 divides D. For each k nontrivial mod 5
        # the first and later cores occupy different residue classes.
        seen = set()
        for n in range(4, 25):
            q = Power(4, 5, n)
            d = min(n-1, 9)
            for k, row in q.at(d):
                if k % 5 == 1:
                    continue
                cores = {strip(w, 5) for w in row}
                self.assertEqual(len(cores), 2)
                self.assertTrue(seen.isdisjoint(cores))
                seen.update(cores)
        self.assertGreater(len(seen), 100)
        self.assertEqual(strip(2**5 * 3**6 * 7, 12), 7)

    def test_lower_exponent(self):
        p = 4201
        row = square_row(p, 11, 1)
        self.assertEqual(row, (4412103, p*1685423346, p*p*1685423346))
        self.no_overlap(p, row, 20)
        p, t = 2521, 211
        u = (3+p*p*t)//11
        row = (3*u, p*3*t, p*p*u*t)
        self.assertEqual(tuple(strip(w,p) for w in row), (365726742, 633, 25722780854))
        self.no_overlap(p, row, 9)

    def no_overlap(self, p, row, count):
        self.assertEqual(value(row), Fraction(4, p*p))
        self.assertEqual(len(set(row)), 3)
        lower = triples(4, p)
        self.assertEqual(len(lower), count)
        cores = {strip(w, p) for v in lower for w in v}
        self.assertTrue(cores.isdisjoint(strip(w, p) for w in row))

    def test_limits(self):
        self.assertEqual(list(Power(4, 5, 1).at(1)), [])
        self.assertEqual(list(Power(4, 5, 5).at(10**9)), [])
        with self.assertRaises(ValueError):
            Power(4, 2, 1).seed()
        with self.assertRaises(ValueError):
            list(Power(4, 5, 2).at(0))
        with self.assertRaises(ValueError):
            square_row(5, 11, 2)
        with self.assertRaises(ValueError):
            strip(0, 2)
        for args in [(1, 1, 5), (0, 2, 4), (1, 2, 0), (4, 5, 2, 0)]:
            with self.assertRaises(ValueError):
                Power(*args)


if __name__ == '__main__':
    unittest.main()
