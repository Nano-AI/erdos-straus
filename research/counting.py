"""Exact counts and a pointwise lower bound for Erdős–Straus slices.

Run from the repository root with python3 -B -m research.counting.
All tests use integer arithmetic. No probability model is involved.
"""
from collections import Counter
from functools import lru_cache
from math import prod

from search import solutions_at
from slice_audit import factor


def slice_factors(p, a):
    """Precondition: p is prime and 1 modulo 4."""
    if not (p % 4 == 1 and 2 < a < p and a % 4 == 3):
        raise ValueError("require 2 < a < p, a = 3 mod 4 and p = 1 mod 4")
    return [(p, 1), *factor((p + a)//4)]


def exact_count(p, a):
    """Count signed exponent vectors with product -1 and identify reversals."""
    counts = Counter({1: 1})
    for r, e in slice_factors(p, a):
        result = Counter()
        for j in range(-e, e+1):
            step = pow(r, j, a)
            for g, count in counts.items():
                result[g*step % a] += count
        counts = result
    assert counts[a-1] % 2 == 0
    return counts[a-1]//2


@lru_cache(maxsize=128)
def groups(a):
    """Sign modulo an odd prime factor, kernel size and subgroup-order tests."""
    fs = list(factor(a))
    q = next(q for q, _ in fs if q % 4 == 3)
    h = prod((r-1)*r**(e-1) for r, e in fs)//2
    divisors = [1]
    for r, e in factor(h):
        divisors = [d*r**i for d in divisors for i in range(e+1)]
    return q, h, [(d, h//d - 1) for d in divisors if d < h]


def lower_bound(p, a):
    """Use the group-growth argument proved on paper in counting.md."""
    fs = slice_factors(p, a)
    q, h, tests = groups(a)
    plus, minus, signed = 1, 1, 1
    positive, negative = [], []
    for r, e in fs:
        if r % a == 1:
            plus *= 2*e+1
        elif r % a == a-1:
            minus *= 2*e+1
            signed *= (-1)**e
        elif pow(r, (q-1)//2, q) == 1:
            positive.append((r, 2*e))
        else:
            negative.append((r*r % a, e))
    b_plus = plus * (minus+signed)//2
    b_minus = plus * (minus-signed)//2
    assert b_minus % 2 == 0
    total = b_minus//2
    # The test d = 1 rules out all parity choices at once if this fails.
    if sum(k for _, k in positive + negative) < h-1:
        return total
    for mask in range(1, 1 << len(negative)):
        steps = positive.copy()
        for i, (g, e) in enumerate(negative):
            parity = (mask >> i) & 1
            steps.append((g, e if e % 2 == parity else e-1))
        if all(sum(k for g, k in steps if pow(g, d, a) != 1) >= need
               for d, need in tests):
            total += b_plus if mask.bit_count() % 2 else b_minus
    return total


def count_direct(p, a):
    return sum(1 for _ in solutions_at(p, (p+a)//4))


def check():
    primes = [p for p in range(5, 1000, 4) if list(factor(p)) == [(p, 1)]]
    checked = total = guaranteed = 0
    for p in primes:
        for a in range(3, p, 4):
            lower, exact = lower_bound(p, a), exact_count(p, a)
            assert 0 <= lower <= exact == count_direct(p, a), (p, a, lower, exact)
            checked += 1
            total += exact
            guaranteed += lower
    print(f'{len(primes)} primes below 1000, {checked} slices, '
          f'{guaranteed} guaranteed, {total} observed triples')
    for p, a, expected in [(1201, 11, (0, 0)), (337201, 11, (8, 20)),
                           (74929, 7, (18, 18)), (60169, 23, (6, 15))]:
        lower, exact = lower_bound(p, a), exact_count(p, a)
        assert (lower, exact) == expected and exact == count_direct(p, a)
        print(p, a, 'guaranteed', lower, 'observed', exact)
    p = 1201
    nonempty = {}
    for a in range(3, p, 4):
        assert lower_bound(p, a) == 0
        actual = count_direct(p, a)
        assert actual == exact_count(p, a)
        if actual:
            nonempty[a] = actual
    assert sum(nonempty.values()) == 11
    print(f'All lower bounds vanish at p={p}. Positive slice counts {nonempty}.')


if __name__ == '__main__':
    check()
