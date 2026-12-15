"""Independent checks for the three searches. Run python3 -B -m unittest test_windows."""
import unittest
from math import isqrt

from multiplier_search import (first_last, first_multiplier, first_x, last_solutions,
                               multiplier_solutions)
from search import solutions_at
from slice_audit import factor


def bounded_pairs(n):
    """Direct finite search from counterexample_iff, including repeats."""
    for x in range(n//4+1, 3*n//4+1):
        a, b = 4*x-n, n*x
        for y in range(max(x, b//a+1), 2*b//a+1):
            z, r = divmod(b*y, a*y-b)
            if not r:
                yield x, y, z


def using_squares(p, m):
    # For 4YZ=Y+Z+pm and 1 <= Y < Z we have Y+Z < pm.
    for x in range(p//4+1, (p+1)//2):
        s = (4*x-p)*m
        disc = s*s-4*x*m
        if disc <= 0:
            continue
        k = isqrt(disc)
        if k*k == disc and (s-k) % 2 == 0:
            yield x, p*((s-k)//2), p*((s+k)//2)


def using_last_curve(p, v):
    Z = (p*v+1)//4
    for x in range(Z//v+1, (2*Z-1)//v+1):
        y, r = divmod(Z*x, v*x-Z)
        if not r:
            yield x, y, p*Z


class WindowTests(unittest.TestCase):
    def test_bounded_with_repeats(self):
        for n in range(2, 100):
            actual = {(x,y,z) for x in range(n//4+1, 3*n//4+1)
                      for y,z,_,_ in solutions_at(n, x)}
            self.assertEqual(set(bounded_pairs(n)), actual, n)

    def test_multiplier_via_squares(self):
        for p in range(5, 450, 4):
            for m in range(1, 25):
                self.assertEqual(set(multiplier_solutions(p,m)), set(using_squares(p,m)), (p,m))

    def test_largest_via_curve(self):
        for p in range(5, 450, 4):
            for v in range(3, 64, 4):
                self.assertEqual(set(last_solutions(p,v)), set(using_last_curve(p,v)), (p,v))

    def test_limits(self):
        for p,expected in [(1129,(3,5,1)), (8803369,(27,4,4)), (30795601,(8,11,8)),
                           (106376209,(18,34,3)), (1411628761,(12,10,9))]:
            self.assertEqual(list(factor(p)), [(p,1)])
            hits = (first_x(p,40), first_multiplier(p,40), first_last(p,40))
            self.assertEqual(tuple(r[0] for r in hits), expected, p)
            for _, (x,y,z) in hits:
                self.assertTrue(0 < x < y < z)
                self.assertEqual(4*x*y*z, p*(x*y+x*z+y*z))


if __name__ == '__main__':
    unittest.main()
