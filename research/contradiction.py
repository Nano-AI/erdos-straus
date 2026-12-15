"""Recheck the two examples with python3 -B -m research.contradiction.

Use the complete divisor lists, then independently check the existing solvers.
"""
from itertools import product

from depth_search import cutoff, pair_solutions, solve
from log_window import candidate_primes, witness
from multiplier_search import last_solutions, multiplier_solutions
from slice_audit import factor


def divisors(n, square=False):
    result = [1]
    for q, exponent in factor(n):
        maximum = (2 if square else 1) * exponent
        result = [d*q**e for d in result for e in range(maximum+1)]
    return result


def negative_factors(n, p):
    """Nonresidue prime factors, counted with multiplicity, by Euler's criterion."""
    return [q for q, e in factor(n) if pow(q, (p-1)//2, p) == p-1 for _ in range(e)]


def check_first_round():
    count = hits = 0
    for p in candidate_primes(1_000_000):
        count += 1
        expected = any(negative_factors(n, p) for n in (p+3, 3*p+1, 4*p+1))
        # The fourth route cannot hit at j=1 by pair_nonresidue.
        actual = bool(witness(p, p//4+1) or next(multiplier_solutions(p, 1), None)
                      or next(last_solutions(p, 3), None))
        assert expected == actual, p
        hits += actual
    print(f'Round-one criterion matched all {count} candidate primes, with {hits} hits.')


def check_converse():
    p, j = 47_881, 43
    assert list(factor(p)) == [(p, 1)] and p % 840 == 1
    a = 4*j-1
    x, N, Z, M = (p+a)//4, 4*p*j+1, (p*a+1)//4, p*p+4*j
    assert a < p and p % a == 1 and j <= cutoff(p)
    assert negative_factors(x, p) == [41, 293]
    assert negative_factors(N, p) == [571, 14_423]
    assert negative_factors(Z, p) == [53, 3_511]
    assert negative_factors(j, p) == [43]

    # x and Z. Test every eligible residue, even those above the diagonal.
    assert not any((u+v) % a == 0 or (1+4*u*v) % a == 0
                   for u, v in product(divisors(x), repeat=2))
    assert not any((Z+d) % a == 0 for d in divisors(Z, square=True))

    # For prime j, j | Y² forces j | Y. Likewise j | xy and j | x+y
    # imply j | x in the pair route. Both give linear congruences on f.
    assert list(factor(j)) == [(j, 1)]
    assert not any((f+1) % (4*j) == 0 for f in divisors(N))
    assert not any((f+p) % (4*j) == 0 for f in divisors(M))

    assert witness(p, x) is None
    assert not list(last_solutions(p, a))
    assert not list(multiplier_solutions(p, j))
    assert not list(pair_solutions(p, j))
    k, route, (x, y, z) = solve(p)
    assert k == 1 and 4*x*y*z == p*(x*y+x*z+y*z)
    print(f'{p} passes all four sign checks in round {j}, which fails all four tests.')
    print(f'Round {k} succeeds by {route}, with {(x, y, z)}.')


def check_repetition():
    p, x = 3_361, 841
    assert list(factor(p)) == [(p, 1)] and p % 840 == 1
    assert 4*x == p+3 and negative_factors(x, p) == [29, 29]
    _, y, z = witness(p, x)
    assert 4*x*y*z == p*(x*y+x*z+y*z)
    print(f'{p} succeeds in round 1 with x = 29².')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so the checks execute.')
    check_first_round()
    check_converse()
    check_repetition()
