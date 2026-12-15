"""Check finite tower certificates against the original rational equation."""
from fractions import Fraction
from math import gcd, isqrt
import unittest

from research.towers import Tower


class TowerTests(unittest.TestCase):
    def verify(self, table, count):
        all_parts = set()
        for n in range(1, count+1):
            for m in range(1, table.limit+1):
                rows = table.solutions(m, n)
                self.assertEqual(tuple(r.q for r in rows), table.choices(n))
                self.assertGreaterEqual(len(rows), table.capacity())
                for row in rows:
                    x, y, z = row.denominators
                    self.assertTrue(0 < x < y < z)
                    self.assertEqual(sum(Fraction(1, w) for w in (x, y, z)),
                                     Fraction(m, table.p**n))
                    valuations = (0, 1, 1) if n == 1 else (0, n-1, n)
                    for w, part, k in zip(row.denominators, row.parts, valuations):
                        self.assertEqual(w, part*table.p**k)
                        self.assertEqual(gcd(part, table.p), 1)
                        self.assertNotIn(part, all_parts)
                        all_parts.add(part)
        return len(all_parts)

    def test_infinite_example(self):
        t = Tower(1381949587201, 4)
        self.assertEqual((t.L, t.v, t.capacity()), (12, 13, 2))
        self.assertEqual(t.p % 840, 1)
        self.assertEqual(t.choices(1), (536483, 2391947))
        self.assertEqual(t.choices(10**30), t.choices(1))
        self.assertEqual(self.verify(t, 30), 3*4*2*30)

    def test_two_residues(self):
        t = Tower(6899, 2)
        self.assertEqual(t.capacity(), 1)
        self.assertEqual([t.choices(n) for n in (1, 2, 3, 4, 5)],
                         [(131,), (131,), (79,), (131,), (79,)])
        self.assertEqual(self.verify(t, 60), 3*2*60)

    def test_fixed_common_numerator(self):
        t = Tower(93550601, 2, common=4, v=5)
        self.assertEqual(t.choices(1), (739, 1559))
        self.assertEqual(t.capacity(), 2)
        self.assertEqual(self.verify(t, 15), 3*2*2*15)

    def test_gap_after_first_rows(self):
        t = Tower(353, 2)
        self.assertTrue(t.solutions(1, 1))
        self.assertTrue(t.solutions(1, 2))
        self.assertFalse(t.solutions(1, 3))
        self.assertEqual(t.capacity(), 0)

    def test_admissibility(self):
        for p in (353, 6899, 93550601):
            for limit in (1, 2, 3):
                t = Tower(p, limit)
                for n in (1, 2, 3, 6, 10):
                    # Calculate the divisor list from complementary pairs.
                    choices = set()
                    for i in range(1, isqrt(t.D)+1):
                        if t.D % i:
                            continue
                        for q in (i, t.D//i):
                            if (2*t.L*(t.v+1) < q and t.L*q+1 < p and
                                    (q+(1 if n == 1 else p**n)) % (t.L*t.v) == 0
                                    and (q-1) % (2*t.L*t.v+1) == 0):
                                choices.add(q)
                    self.assertEqual(t.choices(n), tuple(sorted(choices)))

    def test_invalid(self):
        for values in ((1, 1), (9, 2), (6899, 0), (6899, 3, 4), (6899, 2, 2, 2),
                       (5, 4), (6899, 2, 2, 6899), (6899, 2, 0)):
            with self.assertRaises(ValueError):
                Tower(*values)
        t = Tower(6899, 2)
        for m, n in ((0, 1), (1, 0), (3, 5)):
            with self.assertRaises(ValueError):
                t.solutions(m, n)


if __name__ == "__main__":
    unittest.main()
