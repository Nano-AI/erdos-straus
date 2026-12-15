"""Revisit the missed nonresidue choices in shift_test.py, using distinct triples.
Run with python3 -B slice_audit.py so assertions remain enabled.

For prime p and x < p, every small divisor d of (p*x)^2 is either a divisor
of x^2 or p times a divisor of x^2 at most x. Independently test membership
in the required residue class using products of residues of prime powers.
"""
from collections import Counter
from math import isqrt

from log_window import candidate_primes, witness
from shift_test import first_nonresidue_shift


def factor(n):
    """Yield prime/exponent pairs for a positive integer."""
    q = 2
    while q <= isqrt(n):
        exponent = 0
        while n % q == 0:
            n //= q
            exponent += 1
        if exponent:
            yield q, exponent
        q += 1 if q == 2 else 2
    if n > 1:
        yield n, 1


def residue_test(p, x):
    """Exact when p is prime, 1 < a = 4x-p < p and x < p.

    With b=px coprime to a, d = -b mod a forces b²/d = -b mod a.
    Both denominators exceed b/a > x. Equality y=z would require a | 2.
    """
    a = 4*x - p
    assert 2 < a < p and x < p
    residues = {1}
    for q, power in [(p, 1), *factor(x)]:
        multiples = {pow(q, j, a) for j in range(2*power + 1)}
        residues = {r*t % a for r in residues for t in multiples}
    return (-p*x) % a in residues


def audit(lower=10_000_000, upper=100_000_000):
    first = Counter()
    direction = Counter()
    tested = 0
    for p in candidate_primes(upper):
        if p <= lower:
            continue
        tested += 1
        chosen = (p + first_nonresidue_shift(p)) // 4
        if witness(p, chosen):
            continue
        assert not residue_test(p, chosen)
        width = ((p**23).bit_length() - 1)//20 + 1
        for k in range(1, width+1):
            x = p//4 + k
            hit = witness(p, x)
            assert bool(hit) == residue_test(p, x)
            if k == 1:
                # At a = 3 a single prime factor of x equal to 2 mod 3 suffices.
                assert bool(hit) == any(q % 3 == 2 for q, _ in factor(x))
            elif k == 2:
                # Here x is even. See Dahan, arXiv:2611.08717, Theorem 2.9(b).
                assert bool(hit) == any(q % 7 in (3, 5, 6) for q, _ in factor(x))
            if hit:
                assert x != chosen
                direction["smaller" if x < chosen else "larger"] += 1
                first[k] += 1
                break
        else:
            raise AssertionError(f"No solution in the window for {p}")
    return tested, dict(direction), dict(sorted(first.items()))


if __name__ == "__main__":
    total, directions, indices = audit()
    print("Primes tested", total)
    print("Misses", sum(indices.values()))
    print("Earliest successful x relative to the failed x", directions)
    print("Earliest successful k = x - floor(p/4)", indices)
