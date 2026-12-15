"""Check the third and fourth choices of x against the original search.

Run python3 -B third_slice.py. The full sample consists of the six
Mordell classes in (10 million, 100 million]. The 6,641-prime subset
also missed the first nonresidue choice and both earlier x values.
"""
from collections import Counter

from log_window import candidate_primes, witness
from shift_test import first_nonresidue_shift
from slice_audit import factor

SQUARES = {1, 3, 4, 5, 9}
EXCEPTIONS = {1, 2, 6}


def representatives(m):
    """Return one divisor of m for each attainable remainder mod 11."""
    seen = {1: 1}
    for q, power in factor(m):
        before = tuple(seen.values())
        for j in range(1, power + 1):
            for d in before:
                u = d * q**j
                seen.setdefault(u % 11, u)
    return seen


def classify(residues):
    if residues <= SQUARES:
        return 'square obstruction'
    if residues <= EXCEPTIONS:
        return 'exceptional obstruction'
    return 'solution'


def classify_factors(m):
    """Test shift 11 from prime factors, counting each occurrence."""
    counts = Counter()
    for q, power in factor(m):
        counts[q % 11] += power
    if counts.keys() <= SQUARES:
        return 'square obstruction'
    if counts.keys() <= EXCEPTIONS and counts[2] <= 1 and counts[6] <= 1:
        return 'exceptional obstruction'
    return 'solution'


def fourth_works(x):
    """For p = 4*x - 15 prime > 15. Works for both odd and even x."""
    residues = {q % 15 for q, _ in factor(x)}
    return not (residues <= {1, 2, 4, 8} or residues <= {1, 4, 7, 13})


def construct(p, reps):
    """Recover y and z from opposite remainders of two divisors of b = px."""
    x = (p + 11) // 4
    b = p*x
    seen = {}
    for r in reps.values():
        for c in (1, 3, p, 3*p):
            u = c*r
            v = seen.get(-u % 11)
            if v is not None:
                k = (u + v)//11
                y, z = sorted((k*(b//u), k*(b//v)))
                if not (x < y < z and 4*x*y*z == p*(x*y + x*z + y*z)):
                    raise ArithmeticError((p, u, v))
                return x, y, z
            seen[u % 11] = u
    return None


def audit(lower=10_000_000, upper=100_000_000):
    full, subset, sizes, fourth = Counter(), Counter(), Counter(), Counter()
    for p in candidate_primes(upper):
        if p <= lower:
            continue
        m = (p+11)//12
        x = 3*m
        reps = representatives(m)
        kind = classify(reps.keys())
        if kind != classify_factors(m):
            raise ArithmeticError((p, reps, kind, classify_factors(m)))
        triple = construct(p, reps)
        original = witness(p, x)
        if (kind == 'solution') != bool(original) or bool(triple) != bool(original):
            raise ArithmeticError((p, reps, kind, triple, original))
        full[kind] += 1
        works = fourth_works(x+1)
        if works != bool(witness(p, x+1)):
            raise ArithmeticError((p, x+1, works))
        if witness(p, x-2) or witness(p, x-1):
            continue
        chosen = (p+first_nonresidue_shift(p))//4
        if witness(p, chosen):
            continue
        subset[kind] += 1
        if not triple:
            fourth[kind, works] += 1
        count = len({r*c % 11 for r in reps for c in (1, 3, p, 3*p)})
        sizes[count, bool(triple)] += 1
    return full, subset, sizes, fourth


if __name__ == '__main__':
    all_cases, residual, counts, fourth = audit()
    print('Full range', all_cases)
    print('After the three prior checks', residual)
    print('(number of remainders of divisors of px, success)', dict(sorted(counts.items())))
    print('(third obstruction, fourth success)', dict(sorted(fourth.items())))
