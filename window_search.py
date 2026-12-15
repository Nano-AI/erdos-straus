# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy>=1.13"]
# ///
"""Search the five windows of ErdosStraus/TypeIWindow.lean.

Use 'uv run window_search.py 1201 51586428721'. Plain Python works too,
but factoring an integer of size p² by trial division can take a long time.
The cutoff bounds rounds, not the cost of finding divisors in a round.
"""
import argparse
from functools import lru_cache
from math import prod

from multiplier_search import last_solutions
from research.construction import splits, witness as split_witness
from log_window import witnesses
from slice_audit import factor


def sufficient(p, k):
    """The integer conditions in WindowBound."""
    a = 4*k+3
    return (p <= a*(2*k+1) and
            p**3 + 7*a*p**2 < 16*(a*a-1)*(k+1)**3)


def cutoff(p):
    """Smallest positive sufficient k. Divide the second inequality by a.

    The left side decreases and the right side increases with k.
    """
    if p < 1:
        raise ValueError("p must be positive")
    low, high = 0, 1
    while not sufficient(p, high):
        low, high = high, 2*high
    while high > low+1:
        mid = (high+low)//2
        if sufficient(p, mid):
            high = mid
        else:
            low = mid
    return high


@lru_cache(maxsize=256)
def _prime(q):
    """Verify large proposed prime factors by the Lucas order criterion."""
    from sympy import factorint, isprime
    if q < 2**64:
        return isprime(q)
    if not isprime(q):
        return False
    fs = factorint(q-1)
    if prod(r**e for r,e in fs.items()) != q-1 or not all(_prime(r) for r in fs):
        return False
    # A witness of exact order q-1 proves primality. Failure here just
    # selects the slower exact fallback in factors().
    return any(pow(a,q-1,q) == 1 and all(pow(a,(q-1)//r,q) != 1 for r in fs)
               for a in range(2, 128))


def factors(n):
    """Use accelerated factoring only with verifiable prime factors."""
    if n >= 10**9:
        try:
            from sympy import factorint
        except ImportError:
            pass
        else:
            fs = factorint(n)
            if (all(_prime(q) for q in fs)
                    and prod(q**e for q,e in fs.items()) == n):
                return fs.items()
    return factor(n)


def divisors(n, bound):
    ds = [1]
    for q, e in factors(n):
        ds = [r*q**i for r in ds for i in range(e+1) if r*q**i <= bound]
    return sorted(ds)


def product_witness(p, u, c, d, a):
    """Check the certificate for either product and recover the triple."""
    b, r = divmod(p*u+c, a)
    if r or min(u,c,d,a) < 1 or a >= p or 4*u*c*d != p+a:
        raise ArithmeticError((p,u,c,d,a))
    return u*c*d, b*c*d, p*u*b*d


def product_solutions(p, j, *, use_filter=True):
    """Both product searches. Requires p prime, p = 1 mod 4."""
    for c in divisors(j, j):
        # h = uc. The shift divides pu+c. Knowing the shift determines d.
        u = j//c
        for a in divisors(p*u+c, p-1):
            d, r = divmod(p+a, 4*j)
            if not r:
                yield 'h', product_witness(p, u, c, d, a)

        # g = cd. Knowing d allows an inexpensive character test before
        # factoring p²+4cg. A passing shift determines u.
        d = j//c
        if use_filter and pow(d, (p-1)//2, p) != p-1:
            continue
        for a in divisors(p*p+4*c*j, p-1):
            u, r = divmod(p+a, 4*j)
            if not r:
                yield 'g', product_witness(p, u, c, d, a)


def round_solutions(p, j):
    """One round with repetition across routes. Requires p prime, p = 1 mod 4."""
    x = p//4+j
    for triple in witnesses(p,x):
        yield 'x', triple
    for d,m in splits(p,j):
        yield 't', tuple(sorted(split_witness(p,j,d,m)))
    for triple in last_solutions(p,4*j-1):
        yield 'last', triple
    yield from product_solutions(p,j)


def search(p):
    """Yield (first round, route, triple) once per ordered solution."""
    if p < 5 or p % 4 != 1 or list(factors(p)) != [(p,1)]:
        raise ValueError("require a prime congruent to 1 modulo 4")
    seen = set()
    for j in range(1,cutoff(p)+1):
        for route, triple in round_solutions(p,j):
            x,y,z = triple
            if not (0 < x < y < z and 4*x*y*z == p*(x*y+x*z+y*z)):
                raise ArithmeticError((p,j,route,triple))
            if triple not in seen:
                seen.add(triple)
                yield j,route,triple


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('p', nargs='+', type=int)
    parser.add_argument('--all', action='store_true',
                        help='search to the cutoff and list every triple (use small p)')
    args = parser.parse_args()
    for p in args.p:
        try:
            count = 0
            for j,route,(x,y,z) in search(p):
                if not count:
                    print(f'p = {p}, sufficient cutoff = {cutoff(p)}')
                print(f'Round {j} via {route}. 4/{p} = 1/{x} + 1/{y} + 1/{z}')
                count += 1
                if not args.all:
                    break
            if args.all or count == 0:
                print(f'p = {p}, distinct ordered triples found = {count}')
        except ValueError as exc:
            parser.error(str(exc))
