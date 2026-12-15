"""Compare shared-product tests against independent unit-fraction searches."""
from itertools import product
from math import gcd, isqrt
import unittest

from research.transfers import MixedRow, Shape, normalize, placements, rows, shared
from research.patterns import EXAMPLES, Seed, progression
from search import solutions_at


class Transfers(unittest.TestCase):
    def test_examples(self):
        self.assertEqual(list(shared(337)), [(Shape(5,18,23), Shape(2,45,47))])
        self.assertEqual(list(shared(391441)), [(Shape(19,92,111), Shape(4,437,63))])
        self.assertFalse(list(shared(2521)))
        for one, expected in [(False, [(58,31),(318,23),(644,55)]),
                              (True, [(29,15),(326,15)])]:
            found = [(s.t,s.h) for t in range(1,841) for s in placements(2521,t,one=one)]
            self.assertEqual(found, expected)

    def test_normalization(self):
        for p in [*range(5,801,4),2521]:
            if any(p % q == 0 for q in range(2, isqrt(p)+1)):
                continue
            triples = [(x,y,z) for x in range(p//4+1,3*p//4+1)
                       for y,z,_,_ in solutions_at(p,x)]
            self.assertTrue(triples)
            shapes = {normalize(p, triple) for triple in triples}
            self.assertEqual(len(shapes),len(triples))
            for one, s in shapes:
                self.assertIn(s, placements(p,s.t,one=one))
                self.assertEqual(pow(s.t,(p-1)//2,p),p-1)
            two = {s for one, s in shapes if not one}
            single = {s for one, s in shapes if one}
            pairs = {(s,v) for s,v in product(two,single) if s.t == v.t}
            self.assertEqual(pairs, set(shared(p)), p)
            test = any((p+1) % q == 0 for q in range(3,p+2,4))
            self.assertEqual(bool(two & single), test)
            for s,v in pairs:
                if s.b == v.b:
                    self.assertEqual(s,v)
                else:
                    row = MixedRow(*sorted((s,v)))
                    self.assertEqual(row.L % 4,0)
                    self.assertIn(row,rows(s.t))

    def test_keys(self):
        limit = 15000
        data = [r for t in range(1,limit+1) for r in rows(t)]
        self.assertTrue(data)
        self.assertEqual({r.key()[0] for r in data}, {False,True})
        for cutoff in (None,limit):
            self.assertEqual(len({r.key(cutoff) for r in data}),len(data))
        for r in data:
            x,y = r.left,r.right
            n = r.key()[1]
            self.assertLessEqual(n**3, 64*x.t**2)
            U,A = x.b*y.b,x.a*y.a
            j,rem = divmod(U*(U-A),x.t)
            self.assertEqual(rem,0)
            self.assertGreater(j,0)
            self.assertEqual((x.b*x.b+j)*(y.b*y.b+j),A*U*(j*r.L+1))

    def test_even_example(self):
        s,u = 7,391
        self.assertEqual(s*s+u*u+342,56*s*u)
        r,rem = divmod(s*u-1,342)
        self.assertEqual(rem,0)
        a = Shape(min(r*s,u),max(r*s,u),r*s+u)
        b = Shape(s,r*u,s+r*u)
        self.assertEqual(MixedRow(b,a).L,64)
        self.assertEqual((a.t,a.h,b.h),(21896,447,3135))
        self.assertEqual((a.h+1) % gcd(4*a.t,840),0)
        self.assertEqual(gcd(a.h-1,a.t),2)

    def test_four_classes(self):
        seed = Seed(6, 3)
        self.assertEqual(seed.t, 41*281*2297)
        for mask,p in EXAMPLES:
            c,P = progression([(seed,mask)])
            self.assertEqual(p % P,c)
            self.assertEqual(P,840*seed.t)
            self.assertEqual(p % 840,1)
            self.assertFalse(any(p % q == 0 for q in range(2,isqrt(p)+1)))
            self.assertEqual(gcd(p+1,seed.t),1)
            for name,one in (("II",False),("I",True)):
                hits = placements(p,seed.t,one=one)
                self.assertEqual(bool(hits),name in mask)
                for shape in hits:
                    self.assertEqual(normalize(p,shape.triple(p,one=one)),(one,shape))

    def test_all_sixteen_patterns(self):
        seeds = Seed(6,3),Seed(14,7)
        classes = set()
        for masks in product([m for m,_ in EXAMPLES],repeat=2):
            c,P = progression(zip(seeds,masks))
            classes.add((c,P))
            self.assertEqual(P,840*seeds[0].t*seeds[1].t)
            self.assertEqual(gcd(c,P),1)
            self.assertEqual(c % 840,1)
            for seed,mask in zip(seeds,masks):
                # The tests depend only on the residue, regardless of primality.
                n = P+c
                self.assertEqual(gcd(n+1,seed.t),1)
                for name,one in (("II",False),("I",True)):
                    hits = placements(n,seed.t,one=one)
                    self.assertEqual(bool(hits), name in mask)
                    if len(mask)==2:
                        self.assertIn(seed.pair[one],hits)
                    elif name in mask:
                        self.assertIn(Shape(1,seed.t,seed.q),hits)
        self.assertEqual(len(classes),16)

    def test_bad_patterns(self):
        for args in [(5,3),(6,1),(6,7),(36,3)]:
            with self.assertRaises(ValueError):
                Seed(*args)
        seed = Seed(6,3)
        with self.assertRaises(ValueError):
            progression([(seed,()),(seed,("I",))])
        with self.assertRaises(ValueError):
            progression([(seed,("X",))])
        with self.assertRaises(ValueError):
            progression([],w=5)

    def test_reject_invalid(self):
        with self.assertRaises(ValueError):
            placements(13,0,one=False)
        with self.assertRaises(ValueError):
            Shape(2,6,4)
        with self.assertRaises(ValueError):
            normalize(337,(1,2,3))
        with self.assertRaises(ValueError):
            Shape(1,2,3).triple(337,one=False)
        with self.assertRaises(ValueError):
            MixedRow(Shape(1,2,3),Shape(1,2,3))


if __name__ == "__main__":
    unittest.main()
