"""Shared normalized products in the two types of solutions to 4/p.

Run python3 -B -m research.transfers. The parameter p is assumed prime
and congruent to 1 modulo 4. Integers t are the products b*c of the
undistinguished coprime factors, not the search indices in products.py.
"""
from dataclasses import dataclass
from itertools import combinations, product
from math import gcd, isqrt

from pointwise import divisors


def _check(p):
    if p < 5 or p % 4 != 1:
        raise ValueError("expected a prime congruent to 1 modulo 4")


def _pairs(t):
    """All coprime positive pairs b ≤ c with bc=t."""
    for b in range(1, isqrt(t) + 1):
        c, rem = divmod(t, b)
        if not rem and gcd(b, c) == 1:
            yield b, c


@dataclass(frozen=True, order=True)
class Shape:
    b: int
    c: int
    h: int

    def __post_init__(self):
        if not (0 < self.b <= self.c and gcd(self.b, self.c) == 1
                and self.h > 0 and (self.b + self.c) % self.h == 0):
            raise ValueError("expected a coprime pair and a divisor of its sum")

    @property
    def t(self):
        return self.b * self.c

    @property
    def a(self):
        return (self.b + self.c) // self.h

    def triple(self, p, *, one):
        """Recover a sorted representation. 'one' means Type I."""
        _check(p)
        g, rem = divmod(1 + p*self.h if one else p + self.h, 4*self.t)
        if rem:
            raise ValueError("this placement does not work for the given prime")
        x, y, z = sorted((g*self.t*(p if one else 1),
                          g*self.a*self.b*(1 if one else p),
                          g*self.a*self.c*(1 if one else p)))
        if (not 0 < x < y < z or p*(x*y + y*z + x*z) != 4*x*y*z
                or sum(v % p == 0 for v in (x,y,z)) != (1 if one else 2)):
            raise ArithmeticError((self, p, one))
        return x, y, z


def normalize(p, triple):
    """Return (is_type_I, shape) via the gcd of the three stripped entries."""
    _check(p)
    x, y, z = sorted(triple)
    if not 0 < x < y < z or p*(x*y + y*z + x*z) != 4*x*y*z:
        raise ValueError("expected a solution with distinct positive denominators")
    ordinary = [u for u in (x, y, z) if u % p]
    marked = [u // p for u in (x, y, z) if u % p == 0]
    one = len(marked) == 1
    small, large = ordinary if one else marked
    g = gcd(*ordinary, *marked)
    ga = gcd(small, large)
    b, c = small // ga, large // ga
    shape = Shape(b, c, (b+c) // (ga // g))
    if shape.triple(p, one=one) != (x, y, z):
        raise ArithmeticError((p, triple))
    return one, shape


def placements(p, t, *, one):
    """All shapes of one type at a fixed product, including large Type I t."""
    _check(p)
    if t <= 0:
        raise ValueError("expected a positive product")
    mod = 4*t
    if gcd(p, mod) != 1:
        return ()
    h = pow(-p, -1, mod) if one else (-p) % mod
    if h > t+1:
        return ()
    return tuple(Shape(b,c,h) for b,c in _pairs(t) if (b+c) % h == 0)


def shared(p):
    """Enumerate every pair (Type II, Type I) with the same product."""
    _check(p)
    for t in range(1, (p+1)//3 + 1):
        # These two short residues are forced before any factoring.
        h = -p % (4*t)
        if h > t+1 or pow(h, -1, 4*t) > t+1:
            continue
        left = placements(p,t,one=False)
        if left:
            yield from product(left, placements(p,t,one=True))


@dataclass(frozen=True, order=True)
class MixedRow:
    """Sorted by smaller factor, regardless of the types. L can be any integer ≥4."""
    left: Shape
    right: Shape

    def __post_init__(self):
        if not (self.left.t == self.right.t and self.left.b < self.right.b):
            raise ValueError("expected different ordered factorizations of one product")
        if self.L < 4 or self.L*self.left.t + 1 != self.left.h*self.right.h:
            raise ValueError("shifts must multiply to 1+Lt with L at least 4")

    @property
    def L(self):
        return (self.left.h*self.right.h - 1) // self.left.t

    def key(self, limit=None):
        """Return a code with increasing divisor ranks for all products up to limit.

        With a common limit this follows the priority in MixedRecover.lean.
        With no limit, choose by d³ versus t as in the elementary paper proof.
        """
        def rank(n, d):
            return sorted(divisors(n)).index(d)

        x, y = self.left, self.right
        b, d, t, A = x.b, y.b, x.t, x.a*y.a
        n = b*x.a*self.L
        if limit is not None and limit < t:
            raise ValueError("row is beyond this product limit")
        first = d**3 >= t if limit is None else n**3 <= 64*limit**2
        if first:
            return (True, n, rank(n, b), rank(n, x.a),
                    rank(self.L*b*b-1, x.h), rank(t,d))
        j, rem = divmod(b*d*(b*d-A), t)
        n = b*j
        if rem or j <= 0 or n**3 > 64*t**2:
            raise ArithmeticError(self)
        return (False, n, rank(n, b), rank(b*b+j,d),
                rank((b*b+j)*(d*d+j), A), rank(b+x.c, x.h))


def rows(t):
    """Include even rows that fail the sign or L mod 4 conditions."""
    if t < 1:
        raise ValueError("expected a positive product")
    for (b,c), (d,e) in combinations(_pairs(t), 2):
        for h, k in product(divisors(b+c), divisors(d+e)):
            if h*k >= 4*t+1 and (h*k-1) % t == 0:
                yield MixedRow(Shape(b,c,h), Shape(d,e,k))


if __name__ == "__main__":
    for p in (337, 2521, 391441):
        matches = list(shared(p))
        print(f"p = {p}, {len(matches)} shared pairs")
        for x, y in matches:
            print(f"  t = {x.t}, {x}, {y}")
            print("  Type II", x.triple(p, one=False))
            print("  Type I ", y.triple(p, one=True))
    for one in (False, True):
        shapes = [v for t in range(1,841) for v in placements(2521, t, one=one)]
        print("p = 2521, Type", "I" if one else "II", "through t = 840",
              [(v.t, v.h) for v in shapes])
