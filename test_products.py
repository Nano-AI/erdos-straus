"""Compare product and consecutive-modulus searches with direct enumeration."""

from fractions import Fraction
from math import gcd, isqrt, lcm
import unittest

from research.products import (canonical_products, first_adjacent, product_classes,
                               product_hits, square_step)
from search import solutions_at


def prime(n):
    return n > 1 and all(n % t for t in range(2, isqrt(n) + 1))


def divisors(n):
    return {d for t in range(1, isqrt(n) + 1) if n % t == 0 for d in (t, n // t)}


def raw_products(p, s):
    """Test the divisors in the definition of ProductStep, without inverses."""
    return {(D, q) for D in divisors(s) for q in divisors(4*s*D+1) if (p+q) % (4*s) == 0}


def raw_split(p, s):
    return any((p+4*d) % (4*s-1) == 0 for d in divisors(s*s))


class ProductTests(unittest.TestCase):
    def test_all_small_type_i(self):
        count = 0
        for p in range(5, 1000, 4):
            if not prime(p):
                continue
            expected = {(x, y, z) for x in range(p//4 + 1, 3*p//4 + 1)
                        for y, z, _, _ in solutions_at(p, x)
                        if sum(t % p == 0 for t in (x, y, z)) == 1}
            rows = list(canonical_products(p))
            self.assertEqual({row.triple for row in rows}, expected, p)
            self.assertEqual(len(rows), len(expected), p)
            self.assertEqual(len({row.d for row in rows}), len(rows), p)
            for row in rows:
                x, y, z = row.triple
                self.assertEqual((row.q, row.d*y), (4*x-p, x*(z//p)))
                self.assertEqual(row.s, square_step(row.d))
                self.assertEqual(Fraction(4, p), sum(Fraction(1, t) for t in row.triple))
            count += len(rows)
        self.assertEqual(count, 1395)

    def test_residue_classes(self):
        for d in range(1, 501):
            s = next(t for t in range(1, d+1) if t*t % d == 0)
            self.assertEqual(square_step(d), s)
            eligible = {q for q in divisors(4*d+1) if q % 4 == 3}
            classes = product_classes(d)
            self.assertEqual(set(classes), eligible)
            self.assertEqual(len(set(classes.values())), len(eligible))
            for q, r in classes.items():
                self.assertEqual(((r+q) % (4*s), gcd(r, 4*s)), (0, 1))
        classes = product_classes(26)
        self.assertEqual(classes, {3: 101, 7: 97, 15: 89, 35: 69})
        reduced = sum(gcd(r, 104) == 1 for r in range(1, 104, 4))
        self.assertEqual(Fraction(len(classes), reduced), Fraction(1, 6))

    def test_overlap(self):
        rows = {row.D: row for row in product_hits(277, 8)}
        self.assertEqual({D for D, row in rows.items() if row.direct}, {1})
        self.assertEqual({D for D, row in rows.items() if row.inverse}, {1, 4})
        self.assertEqual(rows[1].triple, (72, 1872, 57616))
        self.assertEqual(rows[4].triple, (80, 520, 57616))
        # d = 8 recurs at s = 8, although its least step is 4.
        self.assertEqual(square_step(rows[1].d), 4)

    def test_disjoint_at_one_step(self):
        self.assertTrue(prime(83477))
        rows = {row.D: row for row in product_hits(83477, 144)}
        self.assertEqual(set(rows), {48, 72})
        self.assertEqual((rows[48].q, rows[48].triple), (43, (20880, 40536345, 1120171852656)))
        self.assertEqual((rows[72].q, rows[72].triple), (619, (21024, 2835320, 116720880480)))
        self.assertTrue(set(rows[48].triple).isdisjoint(rows[72].triple))
        for row in rows.values():
            self.assertEqual(square_step(row.d), 144)

    def test_unbounded_shift(self):
        # Here q > p reverses the order of the first two denominators.
        rows = {row.q: row for row in product_hits(277, 26, bounded=False)}
        self.assertEqual(rows[451].triple, (112, 182, 57616))
        self.assertEqual({row.q for row in product_hits(277, 26)}, {35})
        earlier = {row.q: row for row in product_hits(277, 16)}
        self.assertEqual(rows[451].triple, earlier[171].triple)

    def test_adjacent_by_divisors(self):
        for p in range(5, 201, 4):
            if not prime(p):
                continue
            either = both = None
            for s in range(1, p//2+1):
                products = raw_products(p, s)
                split = raw_split(p, s)
                rows = list(product_hits(p, s, bounded=False))
                self.assertEqual({(row.D, row.q) for row in rows}, products, (p, s))
                self.assertEqual(len(rows), len(products))
                if products or split:
                    either = either or s
                if products and split:
                    both = both or s
            for require_both, expected in ((False, either), (True, both)):
                hit = first_adjacent(p, both=require_both)
                self.assertEqual(hit.s if hit else None, expected, (p, require_both))

    def test_first_adjacent(self):
        p = 78121
        self.assertTrue(prime(p))
        self.assertIsNone(first_adjacent(p, 2))
        first = first_adjacent(p, 3)
        self.assertEqual((first.s, first.products), (3, ()))
        self.assertEqual(first.split_triples, ((21306, 234363, 1664446026),))
        # Requiring both branches at the same index is a stronger condition.
        same = first_adjacent(p, both=True)
        self.assertEqual(same.s, 1776)
        self.assertEqual(next(s for s in range(1, same.s+1)
                              if raw_split(p, s) and raw_products(p, s)), same.s)
        self.assertEqual(len(same.products), 1)
        self.assertEqual(len(same.split_triples), 2)

    def test_product_alone_first(self):
        p = 26041
        self.assertTrue(prime(p))
        self.assertEqual(p % 840, 1)
        hit = first_adjacent(p)
        self.assertEqual((hit.s, hit.split_triples), (17, ()))
        self.assertEqual([(row.D, row.q, row.triple) for row in hit.products],
                         [(1, 3, (6511, 57348888, 3899275176))])
        self.assertFalse(any(raw_split(p, s) for s in range(1, 18)))
        self.assertFalse(any(raw_products(p, s) for s in range(1, 17)))

    def test_three_first_outcomes_at_seventeen(self):
        for p, split, product in ((21841, True, False), (26041, False, True),
                                  (2610721, True, True)):
            self.assertTrue(prime(p))
            self.assertEqual(p % 840, 1)
            first = first_adjacent(p)
            self.assertEqual(first.s, 17)
            self.assertEqual((bool(first.split_triples), bool(first.products)), (split, product))
            self.assertFalse(any(raw_split(p, s) or raw_products(p, s) for s in range(1, 17)))
            self.assertEqual((raw_split(p, 17), bool(raw_products(p, 17))), (split, product))

    def test_product_first_progressions(self):
        # These are representatives of the classes, not necessarily primes.
        # Check the divisibility conditions without the prime-only search.
        for t in range(17, 201, 12):
            if not prime(t):
                continue
            modulus = lcm(840, *(m for m in range(1, 4*t+1) if m % t))
            a = 1 + modulus * ((-4 * pow(modulus, -1, t)) % t)
            self.assertEqual((a % 840, (a+3) % (4*t)), (1, 0))
            self.assertEqual(gcd(a, modulus*t), 1)
            for s in range(1, t+1):
                self.assertFalse(raw_split(a, s), (t, s))
                if s < t:
                    self.assertFalse(raw_products(a, s), (t, s))
            self.assertIn((1, 3), raw_products(a, t))


if __name__ == "__main__":
    unittest.main()
