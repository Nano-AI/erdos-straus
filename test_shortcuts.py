"""Counterexamples to two proposed shortcuts for individual primes."""

from math import isqrt
import unittest

from research.construction import splits, witness
from research.products import product_hits, square_step


def divisors(n):
    return sorted({d for i in range(1, isqrt(n)+1) if n % i == 0 for d in (i,n//i)})


def fixed_b(p, b):
    """All 4abcd = pb+a+c with a <= c, the two multiples interchanged if needed."""
    # p >= 4a²-2a follows by moving a+c to the left and using a<=c.
    for a in range(1, (1+isqrt(4*p+1))//4+1):
        for q in divisors(p*b+a):
            d, r = divmod(q+1, 4*a*b)
            c = (p*b+a)//q
            if r == 0 and a <= c:
                yield a,b,c,d


def early(p, bound):
    products = [(s,row.D,row.q) for s in range(1,bound+1)
                for row in product_hits(p,s) if square_step(row.d) == s]
    split = [(s,d) for s in range(1,bound+1) for d,m in splits(p,s)]
    return products,split


class Shortcuts(unittest.TestCase):
    def test_quadratic_characters(self):
        p, other = 2521, 624961
        for a in (p, other):
            self.assertEqual(divisors(a), [1,a])
            self.assertEqual(a % 840, 1)
        # For odd primes the signs determine the square classes at all
        # powers. For powers of 2 the units are already equal modulo 8.
        self.assertEqual(p % 8, other % 8)
        for r in range(3, 45, 2):
            if divisors(r) == [1,r]:
                self.assertEqual(pow(p,(r-1)//2,r), pow(other,(r-1)//2,r), r)
        self.assertEqual(early(p,11), ([],[]))
        self.assertEqual(early(other,11), ([(11,1,15)], [(3,1),(11,11)]))
        for a, s, t in [(p,58,12),(other,44,14)]:
            self.assertTrue(list(product_hits(a,s)))
            for d,m in splits(a,t):
                x,y,z = witness(a,t,d,m)
                self.assertLess(x,y)
                self.assertLess(y,z)
                break
            else:
                self.fail((a,t))

    def test_small_b(self):
        for p, least, example in [
                (409,2,(1,2,117,1)), (5569,2,(1,2,237,6)), (102001,3,(5,3,232,22))]:
            self.assertEqual(divisors(p), [1,p])
            for b in range(1,least):
                self.assertEqual(list(fixed_b(p,b)), [], (p,b))
            rows = list(fixed_b(p,least))
            self.assertIn(example, rows)
            for a,b,c,d in rows:
                self.assertEqual(4*a*b*c*d, p*b+a+c)
                x, y, z = a*c*d, p*a*b*d, p*b*c*d
                self.assertEqual(4*x*y*z, p*(x*y+x*z+y*z))
        self.assertEqual(5569 % 840, 529)
        self.assertEqual(102001 % 840, 361)


if __name__ == '__main__':
    unittest.main()
