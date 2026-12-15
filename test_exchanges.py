"""Cross-check the local pair solver against complete sets of 1/p triples."""

from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
from math import gcd
import unittest

import pointwise
from research import exchanges as ex


def partition(p):
    """Start with all solutions, independent of the pair-completion routine."""
    vertices = pointwise.triples(1,p)
    stars = defaultdict(set)
    for v in vertices:
        for a in v:
            stars[a].add(v)
    graph = {v: set.union(*(stars[a] for a in v)) - {v} for v in vertices}
    roots = {v for v in vertices if gcd(*v) % p == 0}
    seen, layer = set(), roots
    layers = []
    while layer:
        seen.update(layer)
        layers.append(layer)
        layer = set.union(*(graph[v] for v in layer)) - seen
    return graph, layers


class Exchanges(unittest.TestCase):
    def test_complete_graph(self):
        for p in [1, 2, 3, 5, 9, 12, 37, 241, 409, 2521, 3361]:
            graph, expected = partition(p)
            self.assertEqual(ex.roots(p), expected[0])
            self.assertEqual([len(v) for v in ex.layers(p,len(expected))],
                             list(map(len,expected)))
            self.assertEqual(list(ex.layers(p,len(expected))), expected)
            marked = {tuple(4*n for n in v) for v in pointwise.triples(4,p)}
            self.assertEqual({v for v in graph if ex.is_target(v)}, marked)
            # Full adjacency comparison on the small inputs. On larger inputs
            # the all-vertex computation above already verifies every layer.
            if p <= 241:
                for v, neighbors in graph.items():
                    self.assertEqual(ex.neighbors(p,v), neighbors, v)
            if p == 2521:
                self.assertEqual(len(marked), 9)
                self.assertEqual(len(marked-set.union(*expected)), 5)
            if p == 3361:
                self.assertFalse(graph[3536,67912,7760575888])

    def test_third_exchange(self):
        for p in [241,409,601,1009,1201,2521,2689,3361,4201,29401]:
            self.assertIn(p % 120,(1,49))
            n = ((p+3)//4)*((3*p+1)//4)
            via_sign = any(r % 3 == 2 for r,_ in ex.factors(n))
            sizes, hits = ex.first_target(p,3)
            self.assertEqual(len(sizes),4)
            self.assertEqual(bool(hits),via_sign,p)

    def test_obstruction(self):
        with redirect_stdout(StringIO()) as log:
            ex.verify_closure()
        self.assertIn("65 vertices, 104 entries, 326 edges, 0 targets",log.getvalue())
        p = 29743561
        outside = (31036760,713845464,1384715646453540)
        self.assertTrue(ex.is_target(outside))
        for a in outside:
            self.assertEqual(ex._complete(p,a,ex._certificate_factors),(outside,))


if __name__ == '__main__':
    unittest.main()
