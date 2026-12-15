"""Exact paired solutions. Run python3 -B -m research.paired.

Primality of the example is checked separately in Certificates/PairedPrime.lean.
"""
from itertools import combinations
from math import lcm, prod

from research.construction import first, witness
from slice_audit import factor


def factor23(n):
    """Find a divisor 23 modulo 24, or certify confinement for n = 5 mod 24."""
    if n < 1 or n%24 != 5:
        raise ValueError("require a positive integer congruent to 5 modulo 24")
    left = right = None
    for q, _ in factor(n):
        r = q%24
        if r in (19,23):
            return q if r == 23 else n//q
        if r in (7,11):
            left = q
        if r in (13,17):
            right = q
        if left and right:
            d = left*right
            return d if d%24 == 23 else n//d
    return None


def paired(p, a, c, q):
    """Return two ordered triples from a common divisor q for a prime p."""
    if not (0 < q < p and a > 0 and c > 0):
        raise ValueError("expected 0 < q < p and positive a and c")
    b, rb = divmod(p*c+a, q)
    d, rd = divmod(q+1, 4*a*c)
    k, rk = divmod(p-1, 4*a*c)
    if rb or rd or rk:
        raise ValueError("the pairing conditions fail")
    e = d+k
    one = a*c*e, a*b*e, p*b*c*e
    two = tuple(sorted((a*b*d, p*a*c*d, p*b*c*d)))
    for count, (x,y,z) in enumerate((one,two), 1):
        if (not 0 < x < y < z or sum(n%p == 0 for n in (x,y,z)) != count
                or 4*x*y*z != p*(x*y+x*z+y*z)):
            raise ArithmeticError((p,a,c,q))
    return one,two


def example():
    """A prime chosen so that all odd subproducts of 47, 71, 167 work."""
    primes = (47,71,167)
    Q = prod(primes)
    L = lcm(840,*range(1,45))
    n = (-5*pow(3*L,-1,Q))%Q + 183*Q
    p = 1+L*n
    assert p == 963889519870742275573963201 and 4*Q**3 < p
    assert first(p,11) is None
    rows = {}
    for size in range(1,len(primes)+1,2):
        for subset in combinations(primes,size):
            q = prod(subset)
            one,two = paired(p,2,3,q)
            d = (q+1)//24
            assert two == witness(p,6*d,4*d,9*d)
            rows[q] = one,two
    used = {n for row in rows.values() for triple in row for n in triple}
    assert len(used) == 6*len(rows)
    return p,rows


if __name__ == '__main__':
    p,rows = example()
    print(f'p = {p}')
    for q,(one,two) in rows.items():
        print(f'q = {q}, t = {(q+1)//4}\n  I   {one}\n  II  {two}')
    print(f'{2*len(rows)} triples, {6*len(rows)} different denominators')
