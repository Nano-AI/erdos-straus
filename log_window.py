"""Test a logarithmic search window for distinct Erdős–Straus denominators.

Run with python3 -B log_window.py. This is a finite experiment, not a proof.
"""
from math import isqrt

from search import small_factors_of_square


def candidate_primes(limit):
    """Primes in Mordell's six remaining residue classes, in increasing order."""
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if prime[q]:
            prime[q*q::q] = bytes((limit - q*q) // q + 1)
    for base in range(0, limit + 1, 840):
        for r in (1, 121, 169, 289, 361, 529):
            p = base + r
            if p <= limit and prime[p]:
                yield p


def witnesses(p, x):
    """For prime p and 0 < x < p with 4x > p, try all pairs with x < y < z."""
    a, b = 4*x - p, p*x
    assert 0 < x < p and a > 0
    # Since p is prime and p > x, the divisors d ≤ px of (px)² are
    # all divisors of x², and p times each divisor of x² that is ≤ x.
    for q in small_factors_of_square(x):
        for d in ((q,) if q == x else (q, x*x // q, p*q)):
            y, r = divmod(b + d, a)
            if r or y <= x:
                continue
            z, s = divmod(b + b*b // d, a)
            if not s and y < z:
                assert 4*x*y*z == p*(y*z + x*z + x*y)
                yield x, y, z


def witness(p, x):
    """Return the first solution or None, preserving the single-hit API."""
    return next(witnesses(p, x), None)


def experiment(limit=10_000_000):
    total = missed = 0
    for p in candidate_primes(limit):
        total += 1
        width = p.bit_length()  # Exactly ceil(log₂ p) for these odd primes.
        for k in range(1, min(2 * width, 3*p//4 - p//4) + 1):
            triple = witness(p, p//4 + k)
            if triple:
                if k > width:
                    missed += 1
                    print(f"p={p}, window={width}, first success={k}, triple={triple}")
                break
        else:
            missed += 1
            print(f"p={p}, no hit within {2 * width} candidates")
    print(f"{total - missed} of {total} primes succeeded inside the log₂ window.")


if __name__ == "__main__":
    experiment()
