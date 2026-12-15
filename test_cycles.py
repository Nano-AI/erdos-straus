"""Check the cycle criteria against the original integer factorization of the equation."""

from collections import Counter
from itertools import combinations
from math import isqrt, prod
import unittest

from search import solutions_at


def factors(n):
    """Prime factors with multiplicity."""
    r = 2
    while r <= isqrt(n):
        while n % r == 0:
            yield r
            n //= r
        r += 1
    if n > 1:
        yield n


def divisors(n):
    return {d for t in range(1, isqrt(n) + 1) if n % t == 0 for d in (t, n // t)}


def index_six(p, q, h, a):
    """Return the decisions from the divisor and prime-factor tests separately."""
    if not (2 < q < p and q == 6*h+1 and h % 2 and 2*a+1 >= h):
        raise ValueError("invalid size or exponent")
    if next((i for i in range(1, h+1) if pow(2, i, q) == 1), None) != h:
        raise ValueError("incorrect order of 2")
    m, rem = divmod(p+q, 4 * 2**a)
    if rem:
        raise ValueError("insufficient power of 2 in the first denominator")

    def cube(v):
        return pow(v, 3, q) == 1

    def narrow(v):
        return v == 1 or (pow(v, 3, q) == q-1 and v != q-1)

    images = {pow(d, h, q) for d in divisors(m)}
    by_divisors = not (all(map(cube, images)) or all(map(narrow, images)))
    values = [pow(r, h, q) for r in factors(m)]
    exceptional = [v for v in values if v != 1]
    repeat = len(exceptional) != len(set(exceptional))
    by_primes = not (all(map(cube, values)) or (all(map(narrow, values)) and not repeat))
    return by_divisors, by_primes


def fails_at_31(primes):
    """Failure lists for x = 2m, with primes the factors of m."""
    images = Counter(pow(r, 5, 31) for r in primes)
    if set(images) <= {1, 5, 25}:
        return True
    if set(images) <= {1, 6, 26} and max(images[6], images[26]) <= 1:
        return True
    remaining = Counter(r % 31 for r in primes if r % 31 != 1)
    return any(not (remaining - Counter(row)) for row in (
        (11, 21, 18), (22, 22, 10), (26, 26, 20), (7, 6, 6),
        (19, 17, 17), (28, 12, 24), (22, 22, 17, 17),
    ))


def shortest_at_31(primes):
    """Smallest number of extra prime factors that work, up to three."""
    for count in range(4):
        for subset in combinations(primes, count):
            ds = divisors(2 * prod(subset))
            if any((u+v) % 31 == 0 or (1+4*u*v) % 31 == 0 for u in ds for v in ds):
                return count
    return None


class CycleTests(unittest.TestCase):
    def test_all_even_first_denominators_at_31(self):
        for p in range(33, 20000, 8):
            if list(factors(p)) != [p]:
                continue
            m = (p+31)//8
            primes = list(factors(m))
            direct = any(solutions_at(p, 2*m))
            self.assertEqual(not fails_at_31(primes), direct, p)
            self.assertEqual(shortest_at_31(primes) is not None, direct, p)

    def test_sharp_three(self):
        self.assertTrue(fails_at_31([7, 967]))
        self.assertIsNone(shortest_at_31([7, 967]))
        self.assertEqual(shortest_at_31([17, 17, 331]), 3)
        self.assertFalse(fails_at_31([17, 17, 331]))
        triples = {(y, z) for y, z, _, _ in solutions_at(765241, 191318)}
        self.assertIn((8846185960, 10131790840), triples)

    def test_index_six(self):
        for q, h, a, primes in (
            (31, 5, 2, [3889, 30241, 65521]),
            (223, 37, 18, [234880801, 1776287521]),
        ):
            self.assertEqual(list(factors(q)), [q])
            for p in primes:
                with self.subTest(p=p, q=q):
                    self.assertEqual(list(factors(p)), [p])
                    hit = any(solutions_at(p, (p+q)//4))
                    self.assertEqual(index_six(p, q, h, a), (hit, hit))

    def test_opposite_and_repeated_images(self):
        self.assertEqual([pow(r, 5, 31) for r in factors(1892)], [1, 1, 6, 26])
        self.assertEqual(index_six(30241, 31, 5, 2), (False, False))
        self.assertEqual([pow(r, 5, 31) for r in factors(4097)], [26, 26])
        self.assertEqual(index_six(65521, 31, 5, 2), (True, True))

    def test_insufficient_exponent(self):
        self.assertEqual({pow(d, 5, 31) for d in divisors(6769)}, {1, 5, 6, 26})
        with self.assertRaises(ValueError):
            index_six(54121, 31, 5, 1)
        with self.assertRaises(ValueError):
            index_six(54121, 31, 5, 2)
        self.assertFalse(any(solutions_at(54121, 13538)))
        self.assertTrue(any(solutions_at(54121, 13532)))

    def test_two_sided_capacity(self):
        for p, q, r, a, h, counts in (
            (1201, 11, 1201, 1, 10, (4, 4)),
            (1009, 31, 2, 2, 5, (2, 1)),
            (2689, 15, 2, 2, 4, (2, 2)),
        ):
            x = (p+q)//4
            m, rem = divmod(p*x, r**a)
            self.assertEqual((rem, pow(r, h, q)), (0, 1))
            cycle = {pow(r, i, q) for i in range(h)}
            hits = tuple(len(cycle & {s*d % q for d in divisors(m)}) for s in (1, -1))
            self.assertEqual(hits, counts)
            if sum(hits)+2*a > h:
                self.assertTrue(any(solutions_at(p, x)))
            else:
                # Equality alone does not imply a solution, as this example shows.
                self.assertEqual((p, x, sum(hits)+2*a), (1201, 303, h))
                self.assertFalse(any(solutions_at(p, x)))
