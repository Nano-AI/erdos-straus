"""Check the exact divisor and factor identities, independently of bit costs."""

from math import gcd, isqrt
import unittest

from pointwise import triples


def factors(n):
    return {j for i in range(1, isqrt(n)+1) if n % i == 0 for j in (i,n//i)}


class FirstRow(unittest.TestCase):
    def row(self, m, n, target):
        k, rem = divmod(n+1, m)
        self.assertEqual(rem, 0)
        self.assertEqual(n % target, 0)
        out = triples(m, n)
        self.assertEqual(out[0][0], k)
        offsets = []
        w = n*k
        for x, y, z in out:
            if x != k:
                break
            self.assertGreater(y, w)
            self.assertEqual((y-w)*(z-w), w*w)
            offsets.append(y-w)
        self.assertEqual(offsets, sorted(d for d in factors(w*w) if d <= w))
        self.assertEqual([d for d in offsets if target % d == 0], sorted(factors(target)))
        return offsets

    def test_fixed_four(self):
        for target in range(3, 100, 2):
            n = target if target % 4 == 3 else 3*target
            offsets = self.row(4, n, target)
            least = next(d for d in offsets if d > 1 and target % d == 0)
            self.assertEqual(least, min(factors(target)-{1}))

    def test_larger_numerators(self):
        for n in range(2, 60):
            self.row(n+1, n, n)
            if n % 2:
                self.row((n+1)//2, n, n)
        for m in range(2, 13):
            for target in [5, 7, 9, 12, 15, 25]:
                if gcd(m, target) == 1:
                    self.row(m, (-pow(target,-1,m) % m)*target, target)

    def test_remove_bad_prime_powers(self):
        # Section 2 of listing.tex. This checks removal before the lattice
        # step, including modulus 1 and shared prime powers.
        for n in [1, 2, 3, 4, 6, 36, 72, 171, 2**14*3*5, 7**5*17]:
            for s in range(1, 22):
                b = (n-1).bit_length()
                reduced = n//gcd(n, s**b)
                self.assertEqual(gcd(reduced, s), 1)
                for r in range(s):
                    if gcd(r, s) != 1:
                        continue
                    actual = {d for d in factors(n) if d % s == r}
                    self.assertEqual({d for d in factors(reduced) if d % s == r}, actual)
                    if reduced > 2:
                        inv = pow(s, -1, reduced)
                        for d in actual:
                            first = r or s
                            c = first*inv % reduced
                            self.assertEqual((c+(d-first)//s) % d, 0)


if __name__ == '__main__':
    unittest.main()
