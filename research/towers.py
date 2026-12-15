"""Exact, finite certificates for disjoint triples at all positive powers.

    python3 -B -m research.towers 6899 2
    python3 -B -m research.towers 1381949587201 4 --exponent 3

See ErdosStraus/TowerTable.lean. Failure means that this one choice of
parameters did not supply enough divisors. Other triples may exist.
"""
import argparse
from dataclasses import dataclass
from math import gcd, lcm
from typing import Tuple

from window_search import divisors, factors


@dataclass(frozen=True)
class Solution:
    q: int
    denominators: Tuple[int, int, int]
    parts: Tuple[int, int, int]


class Tower:
    """Use a common numerator L and all admissible divisors of vp+1."""

    def __init__(self, p, limit, common=None, v=None):
        if p < 2 or limit < 1:
            raise ValueError("expected p >= 2 and limit >= 1")
        if limit >= p:
            raise ValueError("the numerator limit must be smaller than p")
        if common is None:
            common = 1
            for m in range(2, limit+1):
                common = lcm(common, m)
                if common >= p:
                    raise ValueError("the common numerator must be smaller than p")
        if common < limit or any(common % m for m in range(1, limit+1)):
            raise ValueError("each numerator from 1 through the limit must divide L")
        v = common+1 if v is None else v
        if not common < v < p:
            raise ValueError("expected L < v < p")
        if list(factors(p)) != [(p, 1)]:
            raise ValueError("p must be prime")
        self.p, self.limit, self.L, self.v = p, limit, common, v
        self.modulus = v*common
        self.D = v*p+1
        self._supply = {}
        for q in divisors(self.D, (p-2)//common):
            if q > 2*common*(v+1) and q % (2*self.modulus+1) == 1:
                self._supply.setdefault(-q % self.modulus, []).append(q)

    def choices(self, n):
        if n < 1:
            raise ValueError("the exponent must be positive")
        residue = 1 if n == 1 else pow(self.p, n, self.modulus)
        return tuple(self._supply.get(residue, ()))

    def capacity(self):
        """Minimum count over *all* exponents, for this construction.

        Multiplication by p permutes the reduced residues. Every member
        of the cycle starting at 1 recurs among n >= 2. Stop on a missing
        residue, so at most len(_supply)+1 residues need be visited.
        """
        residue = 1
        result = len(self._supply.get(1, ()))
        while result:
            residue = residue*self.p % self.modulus
            if residue == 1:
                break
            result = min(result, len(self._supply.get(residue, ())))
        return result

    def solutions(self, m, n):
        """Return the selected triples and their p-free parts in the same order."""
        if not 1 <= m <= self.limit:
            raise ValueError("the requested numerator is outside the chosen range")
        choices = self.choices(n)
        if not choices:
            return []
        p, v = self.p, self.v
        power = p**n
        X = 1 if n == 1 else power
        out = []
        for q in choices:
            a = (X+q)//m
            b = (a//v)*(self.D//q)
            c = v*b
            if n == 1:
                x, y, z = b, p*a, p*c
                parts = (b, a, c)
            else:
                x, y, z = a, power//p*b, power*c
                parts = (a, b, c)
            if not (0 < x < y < z and gcd(a*b*c, p) == 1 and
                    m*x*y*z == power*(y*z+x*z+x*y)):
                raise ArithmeticError("invalid tower row")
            out.append(Solution(q, (x, y, z), parts))
        return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("limit", type=int, help="largest numerator, inclusive")
    parser.add_argument("--common", type=int, help="L (default lcm of the numerators)")
    parser.add_argument("--v", type=int, help="multiplier in vp+1 (default L+1)")
    parser.add_argument("--numerator", type=int, help="row to show (default the limit)")
    parser.add_argument("--exponent", type=int, default=1)
    args = parser.parse_args()
    m = args.limit if args.numerator is None else args.numerator
    try:
        t = Tower(args.p, args.limit, args.common, args.v)
        rows = t.solutions(m, args.exponent)
    except ValueError as error:
        parser.error(str(error))
    count = t.capacity()
    print(f"L = {t.L}, v = {t.v}, vp+1 = {t.D}")
    print(f"Minimum number of triples per fraction over all positive exponents = {count}")
    if not count:
        print("These parameters leave a gap. This does not exclude other solutions.")
    for row in rows:
        print(f"{m}/{args.p}^{args.exponent}, q = {row.q}")
        print("  denominators", *row.denominators)
        print("  p-free parts", *row.parts)


if __name__ == "__main__":
    main()
