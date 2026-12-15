"""Search all integral single-coefficient changes at a target for 4/p.

    python3 -B -m research.flips 17 64901 317209 738499129

The intended input is a prime p = 1 mod 4. The two sharp divisor
bounds also hold for composite p = 1 mod 4, but the interpretation
as a test of arbitrary nonprimitive labels uses primality.
"""
import argparse
from dataclasses import dataclass
from math import gcd

from pointwise import divisors
from research.transfers import Shape


def candidates(p, *, strong=False, prune=True):
    """Coprime ordered pairs left by the sharp bound, before factoring ap+b."""
    if p <= 1 or p % 4 != 1:
        raise ValueError("expected p > 1 congruent to 1 modulo 4")
    n = (p-1)//4 if strong else p-1
    for t in divisors(n):
        d = n//t
        possible = (16*t <= (d+2)*(d+6) if strong else 3*t <= (d+4)*(d+5))
        if prune and not possible:
            # As t grows, the left side increases and the right side decreases.
            break
        for a in divisors(t):
            b = t//a
            if gcd(a,b) == 1:
                yield a,b


@dataclass(frozen=True, order=True)
class Record:
    p: int
    a: int
    b: int
    s: int

    def __post_init__(self):
        p,a,b,s = self.p,self.a,self.b,self.s
        if (p <= 1 or p % 4 != 1 or min(a,b,s) <= 0 or gcd(a,b) != 1
                or (p*a+b) % s or (p-1) % (a*b) or (s+1) % (a*b)
                or all(q % 4 for q in self.quotients)):
            raise ValueError("expected an integral pair with at least one target")

    @property
    def c(self):
        return (self.p*self.a+self.b)//self.s

    @property
    def quotients(self):
        """The integral labels G in Type II, Type I order. A target has 4 | G."""
        t = self.a*self.b
        return (self.s+1)//t, (self.s+self.p)//t

    @property
    def strong(self):
        return all(q % 4 == 0 for q in self.quotients)

    def normal(self, m=1):
        """Return d,u,v,j of the normal form at m=1 or, for a flip, m=4."""
        if m != 1 and (m != 4 or not self.strong):
            raise ValueError("m=4 requires two targets")
        a,b,c = self.a,self.b,self.c
        mod = m*a*b
        d,u,v = (self.p-1)//mod,(self.s+1)//mod,(c+a+b)//mod
        j = (b*u+v)//a
        if (min(d,u,v,j) < 1 or self.p != 1+mod*d or self.s+1 != mod*u
                or c+a+b != mod*v or a*j != b*u+v or d+u+j != m*b*u*v):
            raise ArithmeticError(self)
        return d,u,v,j

    def targets(self):
        """Yield (is Type I, normalized shape) for the one or two targets."""
        for one,q in enumerate(self.quotients):
            if q % 4 == 0:
                a,b = (self.b,self.a) if one else (self.a,self.b)
                yield bool(one), Shape(min(b,self.c),max(b,self.c),(b+self.c)//a)


def records(p, *, strong=False, prune=True):
    """All changes at which one, or optionally both, quotients are targets."""
    for a,b in candidates(p,strong=strong,prune=prune):
        mod = 4*a*b
        for s in divisors(a*p+b):
            if (s+1) % mod == 0 or (not strong and (s+p) % mod == 0):
                yield Record(p,a,b,s)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="+")
    parser.add_argument("--list", action="store_true", help="print individual records")
    args = parser.parse_args()
    for p in args.primes:
        changes = list(records(p))
        flips = list(records(p,strong=True))
        if flips != [r for r in changes if r.strong]:
            raise ArithmeticError("the two searches disagree")
        print(f"p={p}  ordered pairs={sum(1 for _ in candidates(p))}  "
              f"integral changes={len(changes)}  flips={len(flips)}")
        if args.list:
            for r in changes:
                print(f"  (a,b,c,s)={(r.a,r.b,r.c,r.s)}  G={r.quotients}")
                for one,shape in r.targets():
                    print(f"    {'I' if one else 'II'}  {shape.triple(p,one=one)}")


if __name__ == "__main__":
    main()
