"""Search successive first denominators and successive multipliers independently.

The x search allows either one or two multiples of p. The multiplier search
sets y=p*Y, z=p*Z and tests all x for each m. The z search tests one
multiple of p by fixing z=p*(p*v+1)/4. All arithmetic is integral.
"""
from collections import Counter
from math import isqrt

from log_window import candidate_primes, witness
from search import small_factors_of_square
from slice_audit import factor


def small_divisors(n):
    """Enumerate all positive divisors strictly below sqrt(n)."""
    ds = [1]
    bound = isqrt(n-1)
    for prime, power in factor(n):
        ds = [d*prime**i for d in ds for i in range(power+1)
              if d*prime**i <= bound]
    return ds


def multiplier_solutions(p, m):
    """Yield every ordered solution for this m with both y and z multiples of p."""
    if p <= 0 or m <= 0:
        raise ValueError("p and m must be positive")
    n = 4*p*m + 1
    for f in small_divisors(n):
        Y, rem = divmod(f+1, 4)
        if rem or Y*Y % m:
            continue
        Z = (n//f + 1)//4
        x, leftover = divmod(Y*Z, m)
        y, z = p*Y, p*Z
        a = 4*x-p
        if (leftover or not 0 < x < y < z or Y+Z != a*m
                or (a*m)**2 != (Z-Y)**2 + 4*x*m
                or 4*x*y*z != p*(x*y+x*z+y*z)):
            raise ArithmeticError((p, m, f, x, y, z))
        yield x, y, z


def first_multiplier(p, limit):
    for m in range(1, limit+1):
        triple = min(multiplier_solutions(p, m), default=None)
        if triple:
            return m, triple
    return None


def first_x(p, limit):
    for k in range(1, limit+1):
        x = p//4+k
        if x >= p:
            break
        triple = witness(p, x)
        if triple:
            return k, triple
    return None


def last_solutions(p, v):
    """All strict triples with z=p*Z, 4Z=p*v+1. Use v = 4*j-1 for p = 1 mod 4."""
    Z, rem = divmod(p*v+1, 4)
    if p <= 1 or v <= 0 or rem:
        raise ValueError("require p > 1, v > 0 and 4 dividing p*v+1")
    z = p*Z
    for d in small_factors_of_square(Z):
        if d == Z or (Z+d) % v:
            continue
        x, y = (Z+d)//v, (Z+Z*Z//d)//v
        if not 0 < x < y < z or 4*x*y*z != p*(x*y+x*z+y*z):
            raise ArithmeticError((p, v, d, x, y, z))
        yield x, y, z


def first_last(p, limit):
    for j in range(1, limit+1):
        triple = min(last_solutions(p, 4*j-1), default=None)
        if triple:
            return j, triple
    return None


def audit(lower=10_000_000, upper=100_000_000, limit=32):
    """Count the earliest successful round with one, two or three routes."""
    rounds, baseline, earlier, three = Counter(), Counter(), Counter(), Counter()
    worst, examples = 0, []
    worst_three, examples_three = 0, []
    for p in candidate_primes(upper):
        if p <= lower:
            continue
        old = first_x(p, limit)
        if not old:
            raise ArithmeticError(('x limit reached', p, limit))
        k, _ = old
        # No multiplier >= k can improve the combined first round.
        alt = first_multiplier(p, k-1)
        j = alt[0] if alt else k
        last = first_last(p, j-1)
        best = last[0] if last else j
        three[best] += 1
        if best > worst_three:
            worst_three, examples_three = best, []
        if best == worst_three:
            examples_three.append(p)
        rounds[j] += 1
        baseline[k] += 1
        if j < k:
            earlier[k] += 1
        if j > worst:
            worst, examples = j, []
        if j == worst:
            examples.append(p)
    print(f'({lower}, {upper}] in the six classes, {sum(rounds.values())} primes')
    print('x only', sorted(baseline.items()))
    print('combined', sorted(rounds.items()))
    print('strictly earlier', sum(earlier.values()))
    print('worst with two routes', worst, examples)
    print('with largest denominator', sorted(three.items()))
    print('worst with three routes', worst_three, examples_three)
    return rounds, baseline, earlier, three


if __name__ == '__main__':
    for p in (1129, 1201, 2689, 16921, 1_450_849, 8_803_369, 10_051_441,
              30_795_601, 90_108_841, 106_376_209, 1_411_628_761):
        print(p, 'first x', first_x(p, 32), 'first m', first_multiplier(p, 64),
              'first z index', first_last(p, 64))
    audit(0, 10_000_000)
    audit()
