"""Check the finite bound independently, including all triples per small prime."""
from collections import defaultdict
from pathlib import Path
import unittest

from depth_search import cutoff, pair_solutions, solve, sufficient
from multiplier_search import first_x, first_multiplier, first_last
from slice_audit import factor
from test_windows import bounded_pairs


class DepthTests(unittest.TestCase):
    def test_cutoff(self):
        for p in [*range(5, 3000, 4), 8_803_369, 1_411_628_761, 10**45+1]:
            k = cutoff(p)
            self.assertTrue(sufficient(p, k))
            self.assertFalse(sufficient(p, k-1))
            A = 4*k+3
            self.assertLess((p+A)**2, 4*(A*A-1)*(k+1))

    def test_every_small_solution(self):
        for p in range(5, 1000, 4):
            if list(factor(p)) != [(p, 1)]:
                continue
            k = cutoff(p)
            earliest = k+1
            pairs = defaultdict(set)
            for x, y, z in bounded_pairs(p):
                self.assertTrue(x < y < z and z % p == 0, (p,x,y,z))
                indices = [x-p//4]
                if y % p == 0:
                    m, r = divmod((y//p)*(z//p), x)
                    self.assertEqual(r, 0)
                    indices.append(m)
                else:
                    v, r = divmod(4*(z//p)-1, p)
                    self.assertEqual(r, 0)
                    self.assertEqual(v % 4, 3)
                    indices.append((v+1)//4)
                ell = 4*x*y-p*(x+y)
                pairs[ell].add((x,y,z))
                indices.append(ell)
                self.assertTrue(1 <= min(indices) <= k, (p,x,y,z,indices))
                earliest = min(earliest, *indices)
            for ell in range(1, k+1):
                hits = set(pair_solutions(p, ell))
                self.assertEqual(hits, pairs[ell], (p,ell))
                if hits and ell < p:
                    self.assertEqual(pow(ell, (p-1)//2, p), p-1)
            self.assertEqual(solve(p)[0], earliest, p)

    def test_domain(self):
        for n in [-1, 0, 1, 2, 3, 9, 15, 25, 49]:
            with self.assertRaises(ValueError):
                solve(n)

    def test_late_rounds(self):
        """Rebuild each of the three witnesses for every late case in the scan."""
        data = Path(__file__).with_name('three_routes_1e11.txt').read_text()
        rows = data.split('all p with first combined round >= 9 ')[1].splitlines()[1:]
        self.assertEqual(len(rows), 30)
        for row in rows:
            p, earliest, *expected = map(int, row.split())
            self.assertIn(p % 840, (1, 121, 169, 289, 361, 529))
            self.assertEqual(min(expected), earliest)
            for route, j in zip((first_x, first_multiplier, first_last), expected, strict=True):
                index, (x,y,z) = route(p, j)
                self.assertEqual(index, j, (p,route))
                self.assertTrue(0 < x < y < z)
                self.assertEqual(4*x*y*z, p*(x*y+x*z+y*z))
            # Includes the primality check and the fourth route.
            self.assertEqual(solve(p)[0], earliest, p)


if __name__ == '__main__':
    unittest.main()
