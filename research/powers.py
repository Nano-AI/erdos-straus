"""Exact small examples for the three-unit-fraction construction at powers.

    python3 -B -m research.powers 4 5 2
    python3 -B -m research.powers 4 2521 6
    python3 -B -m research.powers 12 36 4 --cofactor 7 --split 2

The default uses one auxiliary prime without factoring the large power.
--split d enumerates all eligible divisors of b**d + 1 and can be slow.
See ErdosStraus/PowerSimultaneous.lean for the unbounded theorem.
"""
import argparse
from dataclasses import dataclass
from itertools import count
from math import gcd, isqrt

from window_search import divisors


def nonsquare_base(base):
    """Return b,h with base=b**h, b nonsquare and h a power of two."""
    if base < 2:
        raise ValueError("the base must be at least two")
    h = 1
    while isqrt(base)**2 == base:
        base, h = isqrt(base), 2*h
    return base, h


def strip(w, base):
    """Remove every prime factor of base from the positive integer w."""
    if w < 1 or base < 2:
        raise ValueError("expected w > 0 and base > 1")
    while True:
        d = gcd(w, base)
        if d == 1:
            return w
        w //= d


def _prime(r):
    return r == 2 or (r > 2 and r % 2 == 1 and all(
        r % d for d in range(3, isqrt(r)+1, 2)))


@dataclass(frozen=True)
class Power:
    m: int
    base: int
    n: int
    cofactor: int = 1

    def __post_init__(self):
        if self.base < 2 or min(self.m, self.n, self.cofactor) < 1:
            raise ValueError("expected base > 1 and positive m, n and cofactor")

    @property
    def target(self):
        return self.cofactor * self.base**self.n

    @property
    def b(self):
        return nonsquare_base(self.base)[0]

    def reduced(self):
        N = self.target
        C = gcd(self.m, N)
        return self.m//C, N//C

    def seed(self):
        """First eligible odd prime in its progression and the Euler exponent.

        Existence uses the nonsquare base and the two coprimality conditions.
        The returned exponent need not fit into the particular input.
        """
        A, P = self.reduced()
        b = self.b
        if gcd(A, b) != 1:
            raise ValueError("the exponent is too small to cancel the common base primes")
        for r in count(3 + (-P-3) % A, A):
            d = (r-1)//2
            if r % 2 and _prime(r) and pow(b, d, r) == r-1:
                return r, d

    def at(self, d, candidates=None):
        """Yield (k, (x,y,z)) for a single split.

        An empty iterator certifies nothing about other splits or existence.
        A supplied list of candidate divisors need not be trusted.
        """
        if d < 1:
            raise ValueError("the split exponent must be positive")
        A, P = self.reduced()
        b = self.b
        if d >= P.bit_length():
            return
        D = b**d
        L, rem = divmod(P, D)
        if rem or L % b:
            return
        if candidates is None:
            candidates = divisors(D+1, D+1)
        for k in sorted(set(candidates)):
            if k < 1 or (D+1) % k or (P+k) % A:
                continue
            x = (P+k)//A
            f = x*((D+1)//k)
            y, z = L*f, P*f
            if not (0 < x < y < z and gcd(x, self.base) == 1 and
                    A*x*y*z == P*(y*z+x*z+x*y)):
                raise ArithmeticError("invalid power construction")
            yield k, (x, y, z)


def square_row(p, k, v):
    """A prime-square example using v | a and k | p*v+1, a=(p²+k)/4.

    The identity only uses integrality. Primality and exclusion at lower
    exponents are separate questions.
    """
    if p < 2 or k < 1 or v < 1 or (p*p+k) % (4*v) or (p*v+1) % k:
        raise ValueError("inadmissible square parameters")
    a = (p*p+k)//4
    b = (a//v)*((p*v+1)//k)
    return a, p*b, p*p*v*b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("base", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--cofactor", type=int, default=1)
    parser.add_argument("--split", type=int, metavar="D",
                        help="enumerate divisors at this exponent of the nonsquare base")
    args = parser.parse_args()
    try:
        target = Power(args.m, args.base, args.n, args.cofactor)
        d, candidates = args.split, None
        if d is None:
            r, d = target.seed()
            candidates = [r]
            print(f"Auxiliary prime {r}")
        print(f"Target {target.m}/{target.target}, split at {target.b}^{d}")
        total = 0
        for k, row in target.at(d, candidates):
            print(f"k = {k}    {row}")
            total += 1
        if total:
            print(f"{total} triples with {3*total} distinct denominators")
        else:
            print("No result for this choice. Other choices may work.")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
