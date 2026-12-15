"""Exact breadth-first search of the pair-exchange graph for 1/p.

Run from the repository root with Python 3.9 or later.

    python3 -B -m research.exchanges 2521 --limit 4
    python3 -B -m research.exchanges --closure
    uv run --with sympy python -B -m research.exchanges --symbolic
    uv run --with sympy python -B -m research.exchanges --table

The module uses the verified factorization backend in window_search. Without
SymPy the backend uses trial division, which is slow on the largest example.
There is no need to enumerate triples for 1/p in advance.
"""

import argparse
from collections import Counter
from itertools import product
from functools import lru_cache
from math import gcd, isqrt, lcm

from window_search import factors


def roots(p):
    """All vertices obtained by multiplying a representation of 1 by p."""
    if p < 1:
        raise ValueError("p must be positive")
    return {(2*p, 3*p, 6*p), (2*p, 4*p, 4*p), (3*p, 3*p, 3*p)}


def is_target(triple):
    """Does dividing all three denominators by four give a solution for 4/p?"""
    return all(a % 4 == 0 for a in triple)


def _half_divisors(n, factorization):
    """The positive divisors of n² up to n, from a factorization of n."""
    ds = [1]
    for q, e in factorization(n):
        powers = [q**i for i in range(2*e + 1)]
        ds = [d*t for d in ds for t in powers if d*t <= n]
    return ds


@lru_cache(maxsize=2048)
def completions(p, a):
    """All sorted triples for 1/p containing a, including repeated entries."""
    return _complete(p, a, factors)


def _complete(p, a, factorization):
    if not 0 < p < a:
        raise ValueError("expected 0 < p < a")
    g = gcd(a-p, p*a)
    h, n = (a-p)//g, p*a//g
    out = []
    for u in _half_divisors(n, factorization):
        b, rem = divmod(u+n, h)
        if rem:
            continue
        c, rem = divmod(n*n//u+n, h)
        if rem or a*b*c != p*(a*b + a*c + b*c):
            raise ArithmeticError((p, a, u))
        out.append(tuple(sorted((a, b, c))))
    return tuple(out)


def neighbors(p, triple):
    """All distinct vertices sharing at least one denominator with triple."""
    a, b, c = sorted(triple)
    if not 0 < p < a or a*b*c != p*(a*b + a*c + b*c):
        raise ValueError("expected a positive representation of 1/p")
    return {v for d in {a, b, c} for v in completions(p, d)} - {(a, b, c)}


def layers(p, limit):
    """Yield each nonempty set at exact distance 0 through limit from the roots."""
    yield from _layers(p, limit, completions)


def _layers(p, limit, complete):
    if limit < 0:
        raise ValueError("limit must be nonnegative")
    layer = roots(p)
    seen = set()
    expanded = set()
    for depth in range(limit + 1):
        if not layer:
            break
        yield layer.copy()
        if depth == limit:
            break
        seen.update(layer)
        # The first expansion of an entry visits the entire clique containing it.
        entries = {a for v in layer for a in v} - expanded
        expanded.update(entries)
        layer = {v for a in entries for v in complete(p, a)} - seen


def first_target(p, limit):
    """Return the layer sizes and first target set, or an empty set if missed."""
    sizes = []
    for layer in layers(p, limit):
        sizes.append(len(layer))
        hits = {v for v in layer if is_target(v)}
        if hits:
            return sizes, hits
    return sizes, set()


def _exceptions():
    """The two finite loops from Section 3, before the primality test."""
    rows = set()

    def keep(j, c, d, h, numerator, denominator):
        height, rem = divmod(numerator, denominator)
        p = (c-1)*height - d
        if rem or height < 49 or p < 241 or p % 120 not in (1, 49):
            return
        if (p+height)**2 % h == 0:
            rows.add((j, c, d, p, height, h))

    for c in (2, 3, 4, 6):
        for d in range(1, c*c+1):
            if c*c % d:
                continue
            for i in range(1, c*c):
                for m in range(i, (c*c-1)//i + 1):
                    num, den = d*(i+m+2*c), c*c-i*m
                    keep(1, c, d, d+i*(num//den), num, den)
            for i in range(1, 65):
                if i == c*d:
                    continue
                square = (i-c*d)**2
                for e in range(1, isqrt(square)+1):
                    if square % e == 0:
                        for h in {e, square//e}:
                            keep(0, c, d, h, h+d*d, i)
    return sorted(rows)


def verify_table():
    """Check the finite exceptions, the isolated example and the distance table."""
    rows = _exceptions()
    expected = [(289, 65, 4), (1009, 209, 1421), (1849, 377, 212), (2689, 545, 9604)]
    if rows != [(0, 6, 36, *row) for row in expected]:
        raise ArithmeticError(rows)
    isolated = (3536, 67912, 7760575888)
    if not is_target(isolated) or neighbors(3361, isolated):
        raise ArithmeticError(isolated)
    print("Finite exceptions and isolated example verified.")
    print("p   layer sizes   targets in last layer")
    for p, sizes, count in (
        (2521, [3, 10, 12, 86, 68], 4),
        (29401, [3, 10, 12, 146, 147, 128], 11),
        (51586428721, [3, 10, 12, 209, 425], 55),
    ):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            raise ArithmeticError(f"{p} is composite")
        actual, hits = first_target(p, len(sizes)-1)
        if actual != sizes or len(hits) != count:
            raise ArithmeticError((p, actual, len(hits)))
        print(p, actual, len(hits), flush=True)


# A covering set of primes for the reduced residual denominators of all 104
# entries. Every prime and every division is checked without a factoring oracle.
_CLOSURE_PRIMES = (
    2, 3, 5, 13, 19, 23, 31, 41, 43, 53, 229, 463, 1759, 3259, 8609, 8747,
    33289, 95947, 396581, 475897, 775919, 2478631, 4957261, 5948713,
    7435891, 7736749, 9914521, 10481657, 14871781, 19829041, 22307671,
    24786301, 25720801, 29743561, 411141883, 2578616401, 182936209717,
    4173016276907,
)


def _certificate_factors(n):
    for q in _CLOSURE_PRIMES:
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        if e:
            yield q, e
    if n != 1:
        raise ArithmeticError(f"unfactored cofactor {n}")


def _component_checks(spheres, counts):
    """Incidences count distinct entries, including in a repeated triple."""
    sizes = [len(layer) for layer in spheres]
    edges = sum(n*(n-1)//2 for n in counts.values())
    summary = (sizes, len(counts), sum(counts.values()), edges)
    if summary != ([3, 10, 12, 32, 8], 104, 188, 326):
        raise ArithmeticError(summary)
    print("Layer sizes", sizes)
    print(f"{sum(sizes)} vertices, {len(counts)} entries, {edges} edges, 0 targets")


def verify_closure():
    """Certify all neighbors of the component at 29,743,561 by trial division."""
    p = 29743561
    for q in _CLOSURE_PRIMES:
        if q < 2 or any(q % d == 0 for d in range(2, isqrt(q)+1)):
            raise ArithmeticError(f"{q} is not prime")
    if p not in _CLOSURE_PRIMES or p % 2520 != 1:
        raise ArithmeticError(p)

    def certified(prime, a):
        return _complete(prime, a, _certificate_factors)

    # We expect nonempty layers through distance four, followed by an empty
    # fifth layer. Every entry in the fourth layer is therefore expanded.
    spheres = list(_layers(p, 5, certified))
    triples = set().union(*spheres)
    counts = Counter(d for v in triples for d in set(v))
    if any(map(is_target, triples)):
        raise ArithmeticError("reachable target")
    _component_checks(spheres, counts)
    a, b, c = 7759190, 178461366, 346178911613385
    if 4*a*b*c != p*(a*b + b*c + c*a) or (4*a, 4*b, 4*c) in triples:
        raise ArithmeticError("invalid outside witness")
    outside = (4*a, 4*b, 4*c)
    if any(certified(p, d) != (outside,) for d in outside):
        raise ArithmeticError("outside witness has an exchange")
    print("Isolated solution for 4/p outside the component", (a, b, c))


def _polynomial_pairs(p, h, n):
    """One orientation of each possible factor pair over Q[p]."""
    from sympy import divisors

    if h.degree() == 0:
        i = int(h.LC())
        if i not in (1, 2, 3, 5):
            raise ArithmeticError(h)
        if n == (i+1)*p:
            base, has_p = None, True
        elif n == p*(p+i):
            base, has_p = (p+i).exquo_ground(i+1), True
        elif n == i*p+1:
            base, has_p = (i*p+1).exquo_ground(i+1), False
        else:
            raise ArithmeticError(n)
        # The prime factors are known by the eight-prime hypothesis.
        for j in range(3 if base is not None else 1):
            for k in range(3 if has_p else 1):
                for d in divisors((i+1)**2):
                    u = p**k*d
                    if base is not None:
                        u *= base**j
                    v = (n*n).exquo(u)
                    if (v-u).LC() >= 0:
                        yield u, v
        return

    # The scalar in front of a monic divisor of n² is forced by h | u+n.
    factors_n = n.monic().factor_list()[1]
    for powers in product(*(range(2*e+1) for _, e in factors_n)):
        u = p**0
        for (f, _), exponent in zip(factors_n, powers):
            u *= f.monic()**exponent
        left, right = u.rem(h), -n.rem(h)
        scalar = right.LC() / left.LC()
        if scalar > 0 and left*scalar == right:
            u *= scalar
            v = (n*n).exquo(u)
            if (v-u).LC() >= 0:
                yield u, v


def _check_shape(p, a, h, n):
    """Check which polynomial completion argument applies to this entry."""
    if h.degree() == 0:
        return
    if a.eval(0) != 0:
        if (h, n) != (a-p, p*a) or a.degree() not in (1, 2):
            raise ArithmeticError(a)
        return
    t = a.exquo(p)
    if t.eval(0) != 1:
        if (h, n) != (t-1, p*t) or t.degree() not in (1, 2):
            raise ArithmeticError(t)
        return
    if (h, n) != ((t-1).exquo(p), t) or t.degree() not in (2, 3):
        raise ArithmeticError(t)
    if t.degree() == 2:
        # For these eight entries T is a multiple of a prescribed prime F.
        for j in (1, 2, 3, 5):
            f = (p+j).exquo_ground(j+1)
            q, rem = t.div(f)
            if rem.is_zero and q.eval(1).is_Integer and q.eval(2521).is_Integer:
                return
        raise ArithmeticError(t)


def verify_symbolic():
    """Verify the finite polynomial graph. The exhaustiveness proof is in the paper."""
    from sympy import Poly, QQ, Symbol

    for prime in (29743561, 148057561):
        forms = {prime}
        for i in (1, 2, 3, 5):
            forms.update(((prime+i)//(i+1), (i*prime+1)//(i+1)))
        if prime % 2520 != 1 or len(forms) != 8:
            raise ArithmeticError(forms)
        if any(q % d == 0 for q in forms for d in range(2, isqrt(q)+1)):
            raise ArithmeticError("composite among the eight forms")

    x = Symbol("p")
    p = Poly(x, x, domain=QQ)
    layer = {tuple(a*p for a in v) for v in roots(1)}
    spheres, seen, expanded = [], set(), set()
    incidences = Counter()
    candidates, common = 0, 1
    shapes = Counter()

    # Sorting by decreasing powers agrees with sorting by values for large p.
    def key(a):
        return (a.degree(), a.all_coeffs())

    while layer:
        if len(spheres) == 5:
            raise ArithmeticError("unexpected sixth layer")
        spheres.append(layer)
        seen.update(layer)
        entries = {a for v in layer for a in v} - expanded
        expanded.update(entries)
        following = set()
        for a in entries:
            h, n = a-p, p*a
            g = h.gcd(n)
            h, n = h.exquo(g), n.exquo(g)
            _check_shape(p, a, h, n)
            shapes[a.degree(), h.degree(), n.degree()] += 1
            for u, v in _polynomial_pairs(p, h, n):
                candidates += 1
                b, c = (u+n).exquo(h), (v+n).exquo(h)
                for t in (a, b, c):
                    common = lcm(common, int(t.clear_denoms()[0]))
                # All coefficient denominators divide 720, so these eight
                # specializations cover p = 1 mod 2520 modulo 4*720.
                valid = set()
                for j in range(8):
                    values = [t.eval(1+2520*j) for t in (a, b, c)]
                    valid.add(all(v.is_Integer for v in values))
                    if all(v % 4 == 0 for v in values):
                        raise ArithmeticError("target")
                if len(valid) != 1:
                    raise ArithmeticError("integrality depends on j")
                if valid.pop():
                    incidences[a] += 1
                    following.add(tuple(sorted((a, b, c), key=key)))
        layer = following - seen
    if (candidates, common) != (312, 720):
        raise ArithmeticError((candidates, common))
    actual = Counter(a for v in seen for a in set(v))
    if actual != incidences:
        raise ArithmeticError("inconsistent incidence counts")
    # Distinct entries stay distinct in the certified specialization.
    if len({a.eval(29743561) for a in expanded}) != len(expanded):
        raise ArithmeticError("collision in specialization")
    for a in expanded:
        if not a.eval(29743561).is_Integer or a.eval(29743561) <= 29743561:
            raise ArithmeticError(a)
    print("Counts by degree of entry, numerator, denominator", dict(sorted(shapes.items())))
    print(f"{candidates} candidate pairs, common coefficient denominator {common}")
    _component_checks(spheres, incidences)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("p", type=int, nargs="?", help="target denominator")
    mode.add_argument("--closure", action="store_true", help="verify the closed component")
    mode.add_argument("--symbolic", action="store_true", help="verify the polynomial graph")
    mode.add_argument("--table", action="store_true", help="verify article examples")
    parser.add_argument("--limit", type=int, default=5, help="maximum distance")
    args = parser.parse_args()
    if args.closure:
        verify_closure()
        return
    if args.symbolic:
        verify_symbolic()
        return
    if args.table:
        verify_table()
        return
    if args.p < 1 or args.limit < 0:
        parser.error("expected positive p and nonnegative distance")
    sizes, hits = first_target(args.p, args.limit)
    print("Layer sizes", sizes)
    if hits:
        print("First distance", len(sizes)-1)
        print("Targets at that distance", len(hits))
        print("One corresponding solution for 4/p", tuple(d//4 for d in min(hits)))
    else:
        print("No target found through distance", args.limit)


if __name__ == "__main__":
    main()
