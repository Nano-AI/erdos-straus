"""Rational arithmetic checks for the law with uniform small projections."""

from fractions import Fraction
from itertools import product
from math import comb, prod
import unittest


def stencil(k):
    # Collapse repeated nodes of Newton's forward difference formula.
    for j in range(k+1):
        coefficient = sum((-1)**(i-j)*comb(2*k, i)*comb(i, j) for i in range(j, k+1))
        yield Fraction(j, 2*k) if k else Fraction(0), coefficient


def resample(t, sizes, degrees, x, y):
    return prod(1-t**b+t**b*n*(u == v)
                for u, v, n, b in zip(x, y, sizes, degrees))


class SieveLaw(unittest.TestCase):
    def test_extrapolator(self):
        for k in range(16):
            nodes = list(stencil(k))
            self.assertLessEqual(sum(abs(c) for _, c in nodes), 8**k)
            self.assertTrue(all(0 <= t <= Fraction(1, 2) for t, _ in nodes))
            for n in range(k+1):
                self.assertEqual(sum(c*t**n for t, c in nodes), 1)
            self.assertNotEqual(sum(c*t**(k+1) for t, c in nodes), 1)

    def test_exact_projections(self):
        sizes = (2, 3, 2, 3)
        degrees = (0, 1, 1, 2)
        k = 2
        points = list(product(*(range(n) for n in sizes)))
        # The event involves all four coordinates. Its density is asymmetric.
        survivors = [y for y in points if y[0] == 0 and y[1] != y[3]
                     and (y[1]+y[2]+2*y[3]) % 3 == 1]
        self.assertGreater(len(survivors), 1)
        mass = {y: Fraction(int(y in survivors), len(survivors)) for y in points}
        correction = {}
        for x in points:
            correction[x] = sum(c * resample(t, sizes, degrees, x, y) * mass[y]
                                for t, c in stencil(k) for y in survivors) / len(points)
        uniform = Fraction(1, len(points))
        eta = uniform / max(correction.values())
        law = {x: uniform + eta*(mass[x]-correction[x]) for x in points}
        self.assertEqual(sum(law.values()), 1)
        for x in points:
            self.assertGreaterEqual(law[x], eta * mass[x])
        self.assertGreater(sum(law[y] for y in survivors), len(survivors)*uniform)
        for mask in product((0, 1), repeat=len(sizes)):
            if sum(b*i for b, i in zip(degrees, mask)) > k:
                continue
            marginal = {}
            for x in points:
                key = tuple(v for v, i in zip(x, mask) if i)
                marginal[key] = marginal.get(key, 0) + law[x]
            self.assertEqual(set(marginal.values()), {Fraction(1, len(marginal))}, mask)


if __name__ == "__main__":
    unittest.main()
