"""Check both divisor tests against the original equation and all six placements."""
from itertools import product
from math import isqrt
import unittest

from research.flips import Record, candidates, records
from research.transfers import normalize
from search import solutions_at


def by_triples(p):
    """Independent enumeration from sorted solutions. No factorization of p-1."""
    alternatives = False
    hits = set()
    for x in range(p//4+1,3*p//4+1):
        for y,z,_,_ in solutions_at(p,x):
            one,sh = normalize(p,(x,y,z))
            a,b,c = sh.a,sh.b,sh.c
            original = (1,p,p) if one else (p,1,1)
            for weights in product((1,p),repeat=3):
                if weights == original or len(set(weights)) == 1:
                    continue
                f,g,h = weights
                if (f*a+g*b+h*c) % (a*b*c):
                    continue
                alternatives = True
                changes = [i for i in range(3) if original[i] != weights[i]]
                if len(changes) != 1:
                    continue
                i, = changes
                # Put the toggled coefficient last. The unchanged coefficients
                # have weights p and 1 in that order.
                rows = [(w,t) for j,(w,t) in enumerate(zip(original,(a,b,c))) if j != i]
                (_,r),(_,s) = sorted(rows,reverse=True)
                k,rem = divmod(p*r+s,(a,b,c)[i])
                if rem:
                    raise ArithmeticError((p,r,s,k))
                hits.add(Record(p,r,s,k))
    return alternatives,hits


class Flips(unittest.TestCase):
    def test_original_equation(self):
        for p in range(5,700,4):
            if any(p % q == 0 for q in range(2,isqrt(p)+1)):
                continue
            any_alt,expected = by_triples(p)
            found = set(records(p))
            self.assertEqual(found,expected,p)
            self.assertEqual(bool(found),any_alt,p)
            for r in found:
                for one,shape in r.targets():
                    triple = shape.triple(p,one=one)
                    self.assertEqual(normalize(p,triple),(one,shape))

    def test_bounds(self):
        for p in range(5,1601,4):
            weak = list(records(p,prune=False))
            self.assertEqual(weak,list(records(p)))
            self.assertEqual([r for r in weak if r.strong],list(records(p,strong=True)))
            for r in weak:
                a,b = r.a,r.b
                d,u,v,j = r.normal()
                self.assertGreaterEqual(u+j,4)
                if (u+d) % 4 == 0:
                    self.assertEqual(((b*u)**2+j) % 4,0)
                self.assertLessEqual(3*a*b,(d+4)*(d+5))
                self.assertEqual(3*a*b == (d+4)*(d+5),(u,j,v) == (1,3,1))
                if r.strong:
                    d,u,v,j = r.normal(4)
                    self.assertLessEqual(16*a*b,(d+2)*(d+6))
                    self.assertEqual(16*a*b == (d+2)*(d+6),(u,j,v) == (1,1,1))

    def test_attainment(self):
        for b in range(1,40):
            a,d = b+1,4*b-2
            r = Record(1+4*a*b*d,a,b,4*a*b-1)
            self.assertEqual(r.normal(4),(d,1,1,1))
            self.assertEqual(16*a*b,(d+2)*(d+6))
        for b in range(11,500,12):
            a,d = (b+1)//3,b-4
            r = Record(1+a*b*d,a,b,a*b-1)
            self.assertEqual(r.normal(),(d,1,1,3))
            self.assertEqual(3*a*b,(d+4)*(d+5))
        self.assertIn(Record(64901,20,59,1179),records(64901))

    def test_certificates(self):
        p = 317209
        self.assertEqual(len(list(candidates(p,strong=True))),9)
        self.assertEqual(list(records(p,strong=True)),[])
        weak = list(records(p))
        self.assertEqual(len(weak),5)
        self.assertIn(Record(p,8,1,2887),weak)
        p = 738499129
        self.assertEqual(len(list(candidates(p))),21)
        self.assertEqual(list(records(p)),[])
        self.assertEqual(list(records(p,strong=True)),[])
        cores = set()
        for one,a,b,c,g in [(False,8,5,83,444879),(True,7,2,47,13748654)]:
            stripped = (g*b*c,g*a*c,g*a*b)
            triple = tuple(t*p if (i == 0) == one else t for i,t in enumerate(stripped))
            kind,shape = normalize(p,triple)
            self.assertEqual((kind,shape.a,shape.b,shape.c),(one,a,b,c))
            cores.update(stripped)
        self.assertEqual(len(cores),6)
        self.assertTrue(all(x % p for x in cores))

    def test_invalid(self):
        for p in (0,1,3,12):
            with self.assertRaises(ValueError):
                list(records(p))
        for row in [(17,1,1,0),(17,1,1,1),(17,1,1,7),(17,2,2,3)]:
            with self.assertRaises(ValueError):
                Record(*row)
        with self.assertRaises(ValueError):
            Record(317209,8,1,2887).normal(4)
