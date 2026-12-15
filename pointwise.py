# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy>=1.13"]
# ///
"""List nondecreasing unit-fraction representations of a positive rational.

    python3 -B pointwise.py 4 1201
    python3 -B pointwise.py --all-numerators 35

See article/differences.tex. The proof of the expected running time assumes
a subpower factoring algorithm. This implementation favors transparent exact
arithmetic and uses window_search's trial division / optional SymPy backend.
No floating-point bounds or probabilistic acceptance tests are used.
"""
import argparse
from functools import lru_cache
from itertools import product
from math import gcd, isqrt

from window_search import divisors as _divisors


@lru_cache(maxsize=2048)
def divisors(n):
    if n <= 0:
        raise ValueError("divisors requires a positive integer")
    return tuple(_divisors(n, n))


def floor_sum(length, slope, offset, modulus):
    """Sum floor((slope*i+offset)/modulus), 0 <= i < length, in logarithmic time."""
    if length < 0 or modulus < 1:
        raise ValueError("negative length or nonpositive modulus")
    total, sign = 0, 1
    while length:
        a, slope = divmod(slope, modulus)
        b, offset = divmod(offset, modulus)
        total += sign * (a * length * (length - 1) // 2 + b * length)
        levels = (slope * (length - 1) + offset) // modulus
        if not levels:
            break
        total += sign * length * levels
        sign = -sign
        length, slope, offset, modulus = levels, modulus, modulus-offset+slope-1, slope
    return total


def rectangle_count(left, right, bottom, top, slope, offset, modulus):
    """Count t = slope*i+offset mod modulus in an inclusive rectangle."""
    if modulus < 1:
        raise ValueError("the modulus must be positive")
    if left > right or bottom > top:
        return 0
    start = slope*left + offset
    length = right-left+1
    return (floor_sum(length, -slope, top-start, modulus)
            - floor_sum(length, -slope, bottom-1-start, modulus))


def rectangle(left, right, bottom, top, slope, offset, modulus):
    """Yield (i,t) in lexicographic order, bisecting only nonempty ranges."""
    count = rectangle_count(left, right, bottom, top, slope, offset, modulus)
    pending = [(left, right, count)] if count else []
    while pending:
        lo, hi, size = pending.pop()
        if lo == hi:
            first = bottom + (slope*lo + offset - bottom) % modulus
            for t in range(first, top+1, modulus):
                yield lo, t
            continue
        mid = (lo+hi)//2
        lower = rectangle_count(lo, mid, bottom, top, slope, offset, modulus)
        if size > lower:
            pending.append((mid+1, hi, size-lower))
        if lower:
            pending.append((lo, mid, lower))


def _first_root(target, exponent):
    """Least r with r**exponent >= target, for positive integers."""
    lo, hi = 0, 1 << ((target.bit_length()+exponent-1)//exponent)
    while hi-lo > 1:
        r = (hi+lo)//2
        if r**exponent >= target:
            hi = r
        else:
            lo = r
    return hi


def cutoffs(m, n):
    """The square, cubic and quintic cutoffs in Pointwise.count_le."""
    return (isqrt(32*n//m)+1,
            _first_root((12*n*n+m**3-1)//m**3, 3),
            _first_root((36*n**3+m**4-1)//m**4, 5))


def _factor_three(value):
    for a in divisors(value):
        for b in divisors(value//a):
            yield a, b, value//(a*b)


def _last(m, p, a, b, c):
    p1, p2, p3 = p
    d, rem = divmod(p1*b+p2*a+p3*c, m*a*b*c)
    if not rem:
        yield a, b, c, d


def _short(m, p, limit, include_bc):
    """One residue class each for y,z, then factor ac, bc and cd."""
    p1, p2, p3 = p
    q, u = gcd(p1, p2), gcd(p2, p3)
    for index in range(limit):
        y = 1 + (-p3*pow(q, -1, m)-1) % m + m*index
        for a, b, d in _factor_three((p3+q*y)//m):
            c, rem = divmod(p1*b+p2*a, q*y)
            if not rem:
                yield a, b, c, d
        z = 1 + (-p1*pow(u, -1, m)-1) % m + m*index
        for a, c, d in _factor_three((p1+u*z)//m):
            b, rem = divmod(p2*a+p3*c, u*z)
            if not rem:
                yield a, b, c, d

    for h in range(1, limit+1):
        for c in divisors(h):
            a = h//c
            for b in divisors(p2*a+p3*c):
                yield from _last(m, p, a, b, c)
            if include_bc:
                b = h//c
                for a in divisors(p1*b+p3*c):
                    yield from _last(m, p, a, b, c)
            d = h//c
            for gap in divisors(p1*p2+m*p3*c*h):
                a, rem = divmod(p1+gap, m*h)
                if not rem:
                    b, rem = divmod(p2*a+p3*c, gap)
                    if not rem:
                        yield a, b, c, d


def relaxed_indices(m, p, limit, a, low_y):
    """List all congruence candidates in a single dyadic y interval.

    p is the triple of complements P1,P2,P3 for a reduced input. The
    returned indices y,z are auxiliary parameters, not denominators.
    """
    p1, p2, p3 = p
    q, u = gcd(p1, p2), gcd(p2, p3)
    step = m*a
    if gcd(step, u*q) != 1 or gcd(a, p1*p3) != 1:
        return
    zmax = min(step*q-1, step*step*limit//(8*low_y))
    if zmax <= m*limit or 2*low_y-1 <= m*limit:
        return
    z0 = -p1*pow(u, -1, step) % step
    y0 = -p3*pow(q, -1, step) % step
    cd0, bd0 = (p1+u*z0)//step, (p3+q*y0)//step
    inv = pow(q*p1, -1, a)
    slope = -u*p3*inv % a
    offset = -(p1*bd0 + p3*cd0)*inv % a
    left, right = (m*limit-z0)//step+1, (zmax-z0)//step
    bottom = (max(low_y-1, m*limit)-y0)//step+1
    top = (2*low_y-1-y0)//step
    for i, t in rectangle(left, right, bottom, top, slope, offset, a):
        yield y0+step*t, z0+step*i


def recover(m, p, a, y, z):
    """Return the unique possible (a,b,c,d), or None for inexact division."""
    p1, p2, p3 = p
    q, u = gcd(p1, p2), gcd(p2, p3)
    cd, er = divmod(p1+u*z, m*a)
    bd, es = divmod(p3+q*y, m*a)
    if er or es:
        return None
    d, rem = divmod(m*a*cd*bd - p1*bd - p3*cd, p2*a)
    if rem or d <= 0 or cd % d or bd % d:
        return None
    return a, bd//d, cd//d, d


def _large(m, n, p, limit):
    p1, p2, p3 = p
    q = gcd(p1, p2)
    # cd > limit, m*a*c*d <= 3*P1, and m*limit < z < m*a*q.
    for a in range(limit//q+1, min(limit, 3*p1//(m*(limit+1)))+1):
        if gcd(a, p1*p3) != 1:
            continue
        low_y = 1 << ((m*limit+1).bit_length()-1)
        while low_y <= 18*n**3 and (m*a)**2*limit >= 8*low_y*(m*limit+1):
            for y, z in relaxed_indices(m, p, limit, a, low_y):
                row = recover(m, p, a, y, z)
                if row is not None:
                    yield row
            low_y *= 2


def _triple(m, n, p, row):
    """Validate the whole gcd pattern and the original rational equation."""
    p1, p2, p3 = p
    a, b, c, d = row
    if not (a > 0 and b > 0 and c > 0 and d > 0 and p1*b >= p2*a >= p3*c):
        return None
    if gcd(a, b*c) != 1 or gcd(b, c) != 1:
        return None
    t1, t2, t3 = a*c*d, b*c*d, a*b*d
    if gcd(p1, t1) != 1 or gcd(p2, t2) != 1 or gcd(p3, t3) != 1:
        return None
    x, y, z = n//p1*t1, n//p2*t2, n//p3*t3
    if x <= y <= z and m*x*y*z == n*(x*y+x*z+y*z):
        return x, y, z
    return None


def triples(m, n):
    """Every sorted solution for m/n, including repeated denominators."""
    if m < 1 or n < 1:
        raise ValueError("numerator and denominator must be positive")
    if m > 3*n:
        return []
    g = gcd(m, n)
    m, n = m//g, n//g
    square, cube, fifth = cutoffs(m, n)
    limit = min(square, cube, fifth)
    need_large = limit < min(cube, fifth)
    found = set()
    for p in product(divisors(n), repeat=3):
        if gcd(*p) != 1 or 3*p[0] < m:
            continue
        for row in _short(m, p, limit, need_large):
            candidate = _triple(m, n, p, row)
            if candidate is not None:
                found.add(candidate)
        if need_large:
            for row in _large(m, n, p, limit):
                candidate = _triple(m, n, p, row)
                if candidate is not None:
                    found.add(candidate)
    return sorted(found)


def unit_sums(m, n, terms=3):
    """For fixed length >= 3 remove one smallest denominator at a time."""
    if terms < 3 or m < 1 or n < 1:
        raise ValueError("expected positive m,n and at least three terms")
    if terms == 3:
        yield from triples(m, n)
        return
    g = gcd(m, n)
    m, n = m//g, n//g
    for x in range(n//m+1, terms*n//m+1):
        for tail in unit_sums(m*x-n, n*x, terms-1):
            if x <= tail[0]:
                yield (x, *tail)


def all_numerators(n, terms=3):
    """Hu's scaling bijection for all positive numerators over the same n."""
    for scaled in unit_sums(1, n, terms):
        for m in divisors(gcd(*scaled)):
            yield m, tuple(d//m for d in scaled)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numbers", type=int, nargs="+", metavar="N")
    parser.add_argument("--all-numerators", action="store_true")
    parser.add_argument("--terms", type=int, default=3)
    parser.add_argument("--count", action="store_true", help="only print the total")
    args = parser.parse_args()
    if min(args.numbers) <= 0 or args.terms < 3:
        parser.error("use positive inputs and at least three terms")
    if args.all_numerators and len(args.numbers) == 1:
        n, = args.numbers
        rows = all_numerators(n, args.terms)
    elif not args.all_numerators and len(args.numbers) == 2:
        m, n = args.numbers
        rows = ((m, xs) for xs in unit_sums(m, n, args.terms))
    else:
        parser.error("supply M N, or --all-numerators N")
    total = 0
    for numerator, denoms in rows:
        if not args.count:
            print(f"{numerator}/{n} = " + " + ".join(f"1/{x}" for x in denoms))
        total += 1
    print(total)


if __name__ == "__main__":
    main()
