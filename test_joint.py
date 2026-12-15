"""Independent checks of the joint-depth examples and the finite sieve."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
import unittest

from research.construction import splits
from research.paired import paired
from research.products import product_hits
from slice_audit import factor


def divisors(n):
    return {d for t in range(1, isqrt(n) + 1) if n % t == 0 for d in (t, n // t)}


def product_rows(s):
    return {(d, w) for d in divisors(s)
            for w in divisors(4*s*d + 1) if w % 4 == 3}


def forbidden(cutoff):
    for s in range(1, cutoff + 1):
        yield 4*s, {-w % (4*s) for _, w in product_rows(s)}
        yield 4*s - 1, {-4*e % (4*s - 1) for e in divisors(s*s)}


class JointTests(unittest.TestCase):
    # (prime, Lucas base, first product index, first split index, pinned factors)
    examples = (
        (26_786_761, 29, 17, 18, (71,)),
        (23_385_443_761, 19, 53, 48, (191,)),
        (26_467_755_544_441, 11, 17, 18, (71, 167, 191)),
        (583_802_442_649_441, 13, 53, 48, (191, 239, 263)),
    )

    def test_first_steps(self):
        for p, base, r, t, qs in self.examples:
            with self.subTest(p=p):
                fs = list(factor(p - 1))
                self.assertEqual(prod(q**e for q, e in fs), p - 1)
                self.assertEqual(pow(base, p - 1, p), 1)
                for q, _ in fs:
                    self.assertGreaterEqual(q, 2)
                    self.assertTrue(all(q % i for i in range(2, isqrt(q) + 1)))
                    self.assertEqual(gcd(pow(base, (p - 1)//q, p) - 1, p), 1)
                self.assertEqual(p % 840, 1)
                self.assertEqual(4*t - 1, min(qs))
                for s in range(1, max(r, t) + 1):
                    a = {(d, w) for d, w in product_rows(s) if (p + w) % (4*s) == 0}
                    b = {e for e in divisors(s*s) if (p + 4*e) % (4*s - 1) == 0}
                    self.assertEqual(a, {(row.D, row.q) for row in
                                         product_hits(p, s, bounded=False)})
                    self.assertEqual(b, {e for e, _ in splits(p, s)})
                    if s < r:
                        self.assertFalse(a)
                    if s == r:
                        self.assertIn((1, 3), a)
                    if s < t:
                        self.assertFalse(b)
                    if s == t:
                        self.assertIn(2*t//3, b)

    def test_odd_subproducts(self):
        for p, _, r, t, qs in self.examples:
            with self.subTest(p=p):
                self.assertLess(4*prod(qs)**2, p)
                self.assertEqual((3*p + 2) % prod(qs), 0)
                used = set()
                for length in range(1, len(qs) + 1, 2):
                    for subset in combinations(qs, length):
                        q = prod(subset)
                        self.assertEqual(q % 24, 23)
                        one, two = paired(p, 2, 3, q)
                        self.assertEqual(4*one[0] - p, q)
                        self.assertEqual(4*two[1], p*(q + 1))
                        self.assertGreater(two[1], p*(min(r, t) - 1))
                        for triple in (one, two):
                            self.assertEqual(sum(Fraction(1, x) for x in triple),
                                             Fraction(4, p))
                            self.assertFalse(used.intersection(triple))
                            used.update(triple)
                self.assertEqual(len(used), 6 * 2**(len(qs) - 1))

    def test_square_obstruction(self):
        for modulus, rows in forbidden(300):
            squares = {x*x % modulus for x in range(modulus) if gcd(x, modulus) == 1}
            self.assertTrue(rows.isdisjoint(squares), modulus)
            self.assertTrue(all(gcd(a, modulus) == 1 for a in rows))

    def test_prefix_sieve(self):
        # Exact comparison of conditioning on 1 mod 840 with a CRT product.
        # Earlier failures may share coordinates, so multiplying their
        # individual failure probabilities would not give this count.
        rows = list(forbidden(6))
        modulus = lcm(840, *(m for m, _ in rows))
        def good(x):
            return all(x % m not in classes for m, classes in rows)
        direct = {x for x in range(1, modulus, 840) if gcd(x, modulus) == 1 and good(x)}
        coords = [q**e for q, e in factor(modulus)]
        parts = [[x*(modulus//d)*pow(modulus//d, -1, d) for x in range(d)
                  if gcd(x, d) == 1 and (x - 1) % gcd(d, 840) == 0] for d in coords]
        live = {0}
        level = 1
        for d, choices in zip(coords, parts):
            level *= d
            live = {(x + y) % modulus for x, y in product(live, choices)
                    if all((x + y) % m not in classes
                           for m, classes in rows if level % m == 0)}
        self.assertTrue(direct)
        self.assertEqual(direct, live)


if __name__ == "__main__":
    unittest.main()
