"""Check the numbers in the LaTeX source independently of the Lean certificates."""

from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import unittest


TEX = (Path(__file__).parent / "article" / "paired-primes.tex").read_text(encoding="utf-8")
P = 68_041


def table(name):
    """Read the actual data rows so a transcription error fails the test."""
    body = TEX.split("% begin " + name + "\n", 1)[1].split("% end " + name, 1)[0]
    return [[cell.strip() for cell in row.strip().removesuffix("\\\\").split("&")]
            for row in body.splitlines()]


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def split(m, t):
    return any((m + 4*d) % (4*t - 1) == 0 for d in divisors(t*t))


class ArticleTests(unittest.TestCase):
    def test_printed_residues(self):
        self.assertTrue(all(P % d for d in range(2, isqrt(P) + 1)))
        self.assertEqual(P % 840, 1)
        rows = table("residues")
        self.assertEqual([int(row[0]) for row in rows], list(range(1, 6)))
        for index, modulus, small, left, right in rows:
            t = int(index)
            q = 4*t - 1
            r = [d for d in divisors(t*t) if d <= t]
            self.assertEqual(int(modulus), q)
            self.assertEqual(list(map(int, small.split(","))), r)
            self.assertEqual(list(map(int, left.split(","))), [(P+4*d) % q for d in r])
            self.assertEqual(list(map(int, right.split(","))), [(4*P*d+1) % q for d in r])
            self.assertFalse(split(P, t))
        self.assertTrue(split(P, 6))

    def test_printed_pairs(self):
        seen = set()
        rows = table("triples")
        self.assertEqual([(int(r[0]), r[2]) for r in rows],
                         [(q, kind) for q in (23, 71) for kind in ("I", "II")])
        for divisor, index, kind, *entries in rows:
            q, t = int(divisor), int(index)
            b, remainder = divmod(3*P+2, q)
            self.assertEqual((remainder, q % 24, 4*t - 1), (0, 23, q))
            d, e = (q+1)//24, (P+q)//24
            triple = tuple(int(n.replace(",", "")) for n in entries)
            expected = (6*e, 2*b*e, 3*P*b*e) if kind == "I" else (2*b*d, 6*P*d, 3*P*b*d)
            self.assertEqual(triple, expected)
            self.assertEqual(sum(Fraction(1, n) for n in triple), Fraction(4, P))
            self.assertEqual(sum(n % P == 0 for n in triple), {"I": 1, "II": 2}[kind])
            seen.update(triple)
        self.assertEqual(len(seen), 12)

    def test_five_exclusions(self):
        classes = table("classes")
        self.assertEqual([int(row[0]) for row in classes], [3, 5])
        for index, modulus, factors, remainders, count in classes:
            t, q = int(index), int(modulus)
            self.assertEqual(q, 4*t - 1)
            expected = divisors(t*t)
            self.assertEqual(list(map(int, factors.strip("$").split(","))), expected)
            forbidden = [(-4*d) % q for d in expected]
            self.assertEqual(list(map(int, remainders.strip("$").split(","))), forbidden)
            self.assertEqual(count.replace("$", ""), f"{q-1-len(set(forbidden))} of {q-1}")
        # Enumerate reduced classes and test t² directly, without the smaller-factor shortcut.
        w = 840 * 11 * 19
        candidates = [a for a in range(1, w, 840) if gcd(a, w) == 1]
        survivors = [a for a in candidates if not any(split(a, t) for t in range(1, 6))]
        self.assertEqual((len(survivors), len(candidates)), (105, 180))
        self.assertEqual(Fraction(len(survivors), len(candidates)), Fraction(7, 12))
        self.assertEqual(Fraction(len(survivors), sum(gcd(a, w) == 1 for a in range(w))),
                         Fraction(7, 2304))

    def test_composite_criterion(self):
        # Solve for u directly. Positivity and the original equation force 0 < x < n.
        for n in range(1, 151):
            factors = divisors(n)
            for t in range(1, 21):
                q = 4*t - 1
                direct = any((x*t) % (q*x-n*t) == 0 for x in range(n*t//q + 1, n))
                self.assertEqual(direct, any(split(m, t) for m in factors), (n, t))


if __name__ == "__main__":
    unittest.main()
