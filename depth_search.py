# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy>=1.13"]
# ///
"""An exhaustive four-route search for p prime and p = 1 mod 4.

Run 'uv run depth_search.py 1411628761'. Plain Python also works, but
trial division without SymPy may be slow on numbers of size p squared.
The cutoff is a theorem. The implementation is checked by tests, not Lean.
"""
import argparse
from math import isqrt

from multiplier_search import last_solutions, multiplier_solutions
from log_window import witness
from slice_audit import factor


def sufficient(p, rounds):
    """ErdosStraus.depth_bound_iff_cube, evaluated with integer arithmetic."""
    A = 4*rounds + 3
    return A**3 > p*p + (2*p+1)*A + 1


def cutoff(p):
    """Smallest positive sufficient bound. Divide by A to see monotonicity."""
    low, high = 0, 1
    while not sufficient(p, high):
        low, high = high, 2*high
    while high > low+1:
        mid = (low+high)//2
        if sufficient(p, mid):
            high = mid
        else:
            low = mid
    return high


def _factors(n):
    # Retain exact trial division outside the deterministic 64-bit range.
    if 10**9 <= n < 2**64:
        try:
            from sympy import factorint
        except ImportError:
            pass
        else:
            return factorint(n).items()
    return factor(n)


def pair_solutions(p, ell):
    """All strict solutions with ell = 4xy - p(x+y), from one factorization."""
    if p < 1 or ell < 1:
        raise ValueError('positive p and ell required')
    n = p*p + 4*ell
    # x < y excludes a factor equal to its partner.
    bound = isqrt(n-1)
    ds = [1]
    for q, e in _factors(n):
        ds = [d*q**i for d in ds for i in range(e+1) if d*q**i <= bound]
    for f in ds:
        x, rx = divmod(p+f, 4)
        y, ry = divmod(p+n//f, 4)
        if rx or ry or ell >= p*x:
            continue
        z, rz = divmod(p*x*y, ell)
        if rz:
            continue
        if not (0 < x < y < z and 4*x*y*z == p*(x*y+x*z+y*z)):
            raise ArithmeticError((p, ell, x, y, z))
        yield x, y, z


def solve(p):
    """Return (round, route, triple) or None after all four routes fail."""
    if p < 5 or p % 4 != 1 or list(factor(p)) != [(p, 1)]:
        raise ValueError('this theorem requires a prime congruent to 1 modulo 4')
    for j in range(1, cutoff(p)+1):
        hit = witness(p, p//4+j)
        if hit:
            return j, 'first denominator', hit
        for route, candidates in (
            ('multiplier', multiplier_solutions(p, j)),
            ('last denominator', last_solutions(p, 4*j-1)),
        ):
            hit = next(candidates, None)
            if hit:
                return j, route, hit
        # pair_nonresidue applies after the primality check above. Skip
        # factoring p²+4j when j is a square modulo p.
        if j >= p or pow(j, (p-1)//2, p) == p-1:
            hit = next(pair_solutions(p, j), None)
            if hit:
                return j, 'pair', hit
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('p', type=int, nargs='+')
    args = parser.parse_args()
    for p in args.p:
        try:
            result = solve(p)
        except ValueError as exc:
            parser.error(str(exc))
        print(f'p = {p}, sufficient cutoff = {cutoff(p)}')
        if result is None:
            print('No hit. Check the implementation and independently verify all failures.')
        else:
            j, route, (x,y,z) = result
            if not (0 < x < y < z and 4*x*y*z == p*(x*y+x*z+y*z)):
                raise ArithmeticError(result)
            print(f'Round {j} via {route}. 4/{p} = 1/{x} + 1/{y} + 1/{z}')
