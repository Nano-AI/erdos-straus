"""Cross-check the three approaches. Run python3 -B -m unittest -v test_research."""
from math import gcd
import unittest

from research.construction import first, splits, witness
from research.counting import exact_count, lower_bound
from research.paired import example, factor23, paired
from slice_audit import factor
from test_windows import bounded_pairs


class ResearchTests(unittest.TestCase):
    def test_factor23(self):
        for n in range(5, 50000, 24):
            q = factor23(n)
            expected = any(n%d == 0 for d in range(23,n+1,24))
            self.assertEqual(q is not None, expected, n)
            if q is not None:
                self.assertEqual((n%q,q%24),(0,23))
        for p in range(25,10000,24):
            if list(factor(p)) == [(p,1)]:
                for a,c in ((2,3),(3,2)):
                    q = factor23(p*c+a)
                    if q is not None:
                        _,two = paired(p,a,c,q)
                        self.assertIn(p*((q+1)//4),two)

    def test_paired(self):
        p, rows = example()
        self.assertEqual(set(rows), {47,71,167,557279})
        self.assertEqual(len({n for row in rows.values() for xyz in row for n in xyz}), 24)
        self.assertEqual(p%840, 1)
        with self.assertRaises(ValueError):
            paired(1201, 2, 3, 47)

    def test_separated_indices(self):
        for p in (1201, 78121, 337201, 51586428721):
            used = set()
            last = p
            t = 1
            while 4*t**3 < p:
                points = [witness(p,t,d,m) for d,m in splits(p,t)]
                for x,y,z in points:
                    self.assertTrue(0 < x < last and p <= y < z)
                    self.assertTrue(used.isdisjoint((x,y,z)))
                if points:
                    last = min(x for x,_,_ in points)
                    used.update(n for xyz in points for n in xyz)
                t += 1

    def test_split_classes(self):
        # Enumerate the original parameters independently of the remainder test.
        for t in range(1, 61):
            q = 4*t-1
            classes = [set() for _ in range(q)]
            for A in range(1, t+1):
                for C in range(1, t//A+1):
                    D, r = divmod(t, A*C)
                    if r or gcd(A, C) != 1:
                        continue
                    residue = (-A * pow(C, -1, q)) % q
                    classes[residue].add((A*A*D, C*C*D))
            for p in range(1, q+1):
                pairs = list(splits(p, t))
                self.assertEqual(set(pairs), classes[p % q], (p,t))
                self.assertLessEqual(len(pairs), 2)
                self.assertEqual(len(set(pairs)), len(pairs))

    def test_all_small_type_II(self):
        for p in range(5, 1000, 4):
            if list(factor(p)) != [(p,1)]:
                continue
            k = 1
            while (4*k+3)*(2*k+1) < p:
                k += 1
            for x,y,z in bounded_pairs(p):
                if y % p:
                    continue
                j, t = x-p//4, y//p
                a = 4*j-1
                d = a*t-x
                self.assertEqual(z % p, 0)
                self.assertEqual((4*t-1)*a, p+4*d)
                self.assertLess(a*(2*t-1), p)
                self.assertLessEqual(min(j,t), k)
                self.assertIn((d,t*t//d), set(splits(p,t)))
                self.assertEqual(witness(p,t,d,t*t//d), (x,y,z))

    def test_delayed_solutions(self):
        p = 78121
        self.assertEqual(list(factor(p)), [(p,1)])
        self.assertEqual(p % 840, 1)
        self.assertEqual(first(p, 2), None)
        for q in (11, 67, 583, 3551):
            t, b = (q+1)//4, (p+1)//q
            self.assertIn((t,t), set(splits(p,t)))
            self.assertEqual(witness(p,t,t,t), (b*t,p*t,p*t*b))
            self.assertTrue(0 < b*t < p*t < p*t*b)

    def test_counting_gap_and_reordering(self):
        p = 1201
        self.assertTrue(all(lower_bound(p,a) == 0 for a in range(3,p,4)))
        self.assertEqual(sum(exact_count(p,a) for a in range(3,p,4)), 11)
        self.assertEqual(set(splits(p,8)), {(64,1),(2,32)})
        self.assertEqual(witness(p,8,64,1), (312,9608,46839))
        self.assertEqual(witness(p,39,39**2,1), (312,46839,9608))


if __name__ == '__main__':
    unittest.main()
