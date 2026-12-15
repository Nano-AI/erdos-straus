"""Check the five-window search against direct enumeration and saved certificates."""
import re
import unittest
from collections import Counter
from pathlib import Path

from log_window import witnesses
from search import solutions_at
from slice_audit import factor
from test_windows import bounded_pairs
from window_search import (cutoff, product_solutions, product_witness, round_solutions,
                           search, sufficient)


ROOT = Path(__file__).resolve().parent
SMALL = [p for p in range(5, 1000, 4) if list(factor(p)) == [(p,1)]]


class FiveWindowTests(unittest.TestCase):
    def test_complete_search(self):
        for p in SMALL + [1201]:
            actual = [t for _, _, t in search(p)]
            self.assertEqual(len(actual), len(set(actual)), p)
            self.assertEqual(set(actual), set(bounded_pairs(p)), p)
        for n in (0, 2, 3, 9, 21):
            with self.assertRaises(ValueError):
                next(search(n))

    def test_cutoff(self):
        for p in SMALL + [1201, 51586428721, 10**100+1]:
            k = cutoff(p)
            self.assertTrue(sufficient(p,k))
            self.assertFalse(sufficient(p,k-1))
        self.assertEqual(cutoff(51586428721), 882906)

    def test_first_slices(self):
        for p in SMALL:
            for j in range(1, min(12,p//2)+1):
                x = p//4+j
                expected = {(x,y,z) for y,z,_,_ in solutions_at(p,x)}
                self.assertEqual(set(witnesses(p,x)), expected, (p,j))

    def test_product_pruning(self):
        for p in SMALL:
            self.assertEqual(bool(list(product_solutions(p,1))),
                             any(q%4 == 3 for q,_ in factor(p+1)), p)
            for j in range(1, 18):
                self.assertEqual(list(product_solutions(p,j)),
                                 list(product_solutions(p,j,use_filter=False)), (p,j))
            for r,_ in factor(p-1):
                if r%4 == 3 and list(product_solutions(p,r)):
                    self.assertTrue(any(route in ('x','last')
                                        for route,_ in round_solutions(p,(r+1)//4)), (p,r))

    def test_late_certificates(self):
        data = (ROOT/'three_routes_1e11.txt').read_text()
        late = data.split('all p with first combined round >= 9 ')[1].splitlines()[1:]
        cert = (ROOT/'Certificates/LateProducts.lean').read_text()
        rows = [tuple(map(int,m)) for m in re.findall(
            r'^  \((\d+), (\d+), (\d+), (\d+), (\d+)\)', cert, re.MULTILINE)]
        self.assertEqual([r[0] for r in rows], [int(line.split()[0]) for line in late])
        self.assertEqual(len(rows), 30)
        rounds = Counter()
        for p,u,c,d,a in rows:
            j, route, triple = next(search(p))
            self.assertEqual((j,route,triple), (u*c,'h',product_witness(p,u,c,d,a)), p)
            rounds[j] += 1
        self.assertEqual(rounds, {1:19,2:6,4:3,5:1,6:1})


if __name__ == '__main__':
    unittest.main()
