"""Compare a small nonresidue shift with the full logarithmic search.

Run with python3 -B shift_test.py. The defaults exclude the sample used to
choose C = 23/20. All tests require three distinct positive denominators.
"""
from collections import Counter
from math import isqrt

from log_window import candidate_primes, witness


def first_nonresidue_shift(p):
    """Least prime q = 3 mod 4 with p a quadratic nonresidue modulo q."""
    for q in range(3, p, 4):
        if all(q % t for t in range(3, isqrt(q) + 1, 2)):
            if pow(p, (q-1)//2, q) == q-1:
                return q
    raise ValueError(f"No such q below {p}")


def trial(p):
    """Return first feasible k in the rounded window, first NR q, and its success."""
    # Odd p gives nonintegral log₂(p^23)/20. Compute the ceiling exactly.
    width = ((p**23).bit_length() - 1)//20 + 1
    q = first_nonresidue_shift(p)
    selected = (p + q)//4
    hit = witness(p, selected)
    for k in range(1, width + 1):
        x = p//4 + k
        result = hit if x == selected else witness(p, x)
        if result:
            return k, q, bool(hit)
    return None, q, bool(hit)


def experiment(lower=10_000_000, upper=100_000_000):
    """Check lower < p ≤ upper in the six Mordell classes."""
    counts = Counter()
    worst = (0, 0)
    for p in candidate_primes(upper):
        if p <= lower:
            continue
        k, q, hit = trial(p)
        counts["tested"] += 1
        counts["first nonresidue works"] += int(hit)
        if k is None:
            print("Outside the rounded bound", p)
            counts["rounded misses"] += 1
            continue
        counts["rounded hits"] += 1
        # For p = 1 mod 4, x - p/4 = k - 1/4. No floating-point logs.
        if 20*k - 5 >= (p**23).bit_length():
            counts["unrounded misses"] += 1
            print("Outside the unrounded bound", p, k)
        if k > worst[0]:
            worst = (k, p)
    print(f"Interval ({lower}, {upper}]", dict(counts))
    print("Largest successful index and first prime attaining it", worst)


if __name__ == "__main__":
    experiment()
