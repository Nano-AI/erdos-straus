"""Exact product and consecutive-modulus searches for primes p ≡ 1 (mod 4).

Run python3 -B -m research.products from the project root. The searches
assume p is prime. They check the congruence and each returned identity.
"""

from dataclasses import dataclass
from math import gcd, isqrt, prod

from research.construction import splits, witness
from slice_audit import factor


def _divisors(n):
    for k in range(1, isqrt(n) + 1):
        if n % k == 0:
            yield k
            if k*k != n:
                yield n // k


def square_step(d):
    """Least positive s with d dividing s²."""
    if d < 1:
        raise ValueError("d must be positive")
    return prod(r**((e+1)//2) for r, e in factor(d))


def product_classes(d):
    """Return the eligible shifts and corresponding prime classes modulo 4s."""
    modulus = 4 * square_step(d)
    return {q: (-q) % modulus for q in sorted(_divisors(4*d+1)) if q % 4 == 3}


@dataclass(frozen=True)
class ProductRow:
    s: int
    D: int
    q: int
    direct: bool
    inverse: bool
    triple: tuple

    @property
    def d(self):
        return self.s * self.D


def _triple(p, d, q):
    x, rx = divmod(p + q, 4)
    k, rk = divmod(x + p*d, q)
    y, ry = divmod(x*k, d)
    z = p*k
    if (rx or rk or ry or min(x, y, z) <= 0
            or 4*x*y*z != p*(x*y + x*z + y*z)):
        raise ArithmeticError((p, d, q))
    # For the existence test q can exceed p and x can exceed y.
    return tuple(sorted((x, y, z)))


def _check(p):
    if p < 5 or p % 4 != 1:
        raise ValueError("expected a prime congruent to 1 modulo 4")


def product_hits(p, s, *, bounded=True):
    """Yield one row per successful D dividing s, including nonminimal s.

    The default enforces q < p for counting ordered Type I solutions.
    With bounded=False this is the ProductStep existence test in Adjacent.lean.
    Both tests use the same two residues for every D, without factoring 4sD+1.
    """
    _check(p)
    if s < 1:
        raise ValueError("s must be positive")
    if gcd(p, 4*s) != 1:
        return
    a = (-p) % (4*s)
    b = pow(a, -1, 4*s)
    if min(a, b) > 2*s:
        return
    for D in _divisors(s):
        n = 4*s*D + 1
        direct = a <= 2*s and n % a == 0
        inverse = b <= 2*s and n % b == 0
        if not (direct or inverse):
            continue
        if direct and inverse and a*b != n:
            raise ArithmeticError((p, s, D, a, b))
        q = a if direct else n // b
        if bounded and q >= p:
            continue
        yield ProductRow(s, D, q, direct, inverse, _triple(p, s*D, q))


def canonical_products(p):
    """Yield all strictly ordered Type I solutions exactly once.

    The least s for d = sD is characterized by s/D being squarefree.
    The inequality 2s < p follows from s dividing x and 4x = p+q < 2p.
    """
    _check(p)
    for s in range(1, p//2 + 1):
        for row in product_hits(p, s):
            if all(e == 1 for _, e in factor(s // row.D)):
                yield row


@dataclass(frozen=True)
class Adjacent:
    s: int
    products: tuple
    split_triples: tuple


def first_adjacent(p, limit=None, *, both=False):
    """Return the earliest s with a hit modulo 4s or 4s−1, or None.

    Setting both=True requires a hit on each side at that same index.
    The optional limit is inclusive. The search always enforces 2s < p.
    """
    _check(p)
    stop = p//2 if limit is None else min(limit, p//2)
    for s in range(1, stop + 1):
        rows = tuple(product_hits(p, s, bounded=False))
        triples = tuple(tuple(sorted(witness(p, s, d, m))) for d, m in splits(p, s))
        if both and not (rows and triples):
            continue
        if rows or triples:
            return Adjacent(s, rows, triples)
    return None


if __name__ == "__main__":
    print("d = 26, shifts and prime classes modulo 104", product_classes(26))
    for p, s in ((277, 8), (83477, 144)):
        for row in sorted(product_hits(p, s), key=lambda r: r.D):
            print(f"p = {p}, s = {s}, d = {row.d}, q = {row.q}, {row.triple}")
    print("First combined success for p = 78121", first_adjacent(78121))
