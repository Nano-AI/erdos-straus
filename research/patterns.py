"""Prescribe the two placement tests independently at selected products.

Run python3 -B -m research.patterns for the four Lean-checked primes.
A mask contains "II" for the ordinary distinguished entry and "I" for
the entry with a factor of p. This code produces reduced progressions.
One still needs a prime in a progression to get a prime example.
"""
from dataclasses import dataclass
from math import gcd

from research.transfers import Shape, placements


@dataclass(frozen=True)
class Seed:
    """A polynomial pair and an auxiliary divisor q for one-sided requests.

    The easier-to-test local coprimality conditions suffice here. Lean
    forces them uniformly by taking a multiple of 28 and of q and q−1.
    """
    a: int
    q: int

    def __post_init__(self):
        if self.a < 2 or self.a % 2 or self.q < 3 or self.q % 4 != 3 or self.a % self.q:
            raise ValueError("a must be positive even and q a divisor that is 3 modulo 4")
        left, right = self.pair
        t = left.t
        if gcd((left.h-1)*(self.q-1), t) != 1:
            raise ValueError("this parameter can force a common factor with p+1")
        if (left.t != right.t or left.a != self.a or right.a != self.a
                or left.h*right.h != 1+(self.a+2)**2*t
                or left.h % 4 != 3 or (t+1) % self.q):
            raise ArithmeticError("invalid polynomial identities")

    @property
    def pair(self):
        a = self.a
        s = a*a+a-1
        u = (a+1)*s-a
        r = a*a*(a+2)**2-a-1
        return (Shape(u, r*s, (r*s+u)//a), Shape(s, r*u, (r*u+s)//a))

    @property
    def t(self):
        return self.pair[0].t

    def residue(self, mask):
        """One reduced residue modulo 4t with exactly the requested outcomes."""
        mask = frozenset(mask)
        if not mask <= {"I", "II"}:
            raise ValueError("expected a subset of {'I', 'II'}")
        t, q = self.t, self.q
        z = t+(t+1)//q
        if not (t+1 < z < 4*t and q*z == 1+(q+1)*t):
            raise ArithmeticError("incorrect inverse")
        if len(mask) == 2:
            h = self.pair[0].h
        elif "II" in mask:
            h = q
        elif "I" in mask:
            h = z
        else:
            h = 4*t-1
        c = 4*t-h
        if c % 4 != 1 or gcd(c*(c+1), t) != 1:
            raise ArithmeticError("prescribed class failed its local conditions")
        return c


def progression(requests, *, w=1, modulus=840):
    """Combine (Seed, mask) pairs with p ≡ w modulo the supplied modulus.

    The caller supplies products coprime to each other and to the initial
    modulus. The return value is (least nonnegative residue, modulus).
    """
    if modulus < 1 or modulus % 4 or w % 4 != 1 or gcd(w, modulus) != 1:
        raise ValueError("expected a reduced progression forcing p ≡ 1 modulo 4")
    c = w % modulus
    for seed, mask in requests:
        t = seed.t
        if gcd(t, modulus) != 1:
            raise ValueError("the product must be coprime to the previous moduli")
        local = seed.residue(mask)
        c += modulus * ((local-c)*pow(modulus, -1, t) % t)
        modulus *= t
        if (c-local) % (4*t) or not 0 <= c < modulus or gcd(c, modulus) != 1:
            raise ArithmeticError("inconsistent CRT output")
    return c, modulus


# Lucas certificates and both positive and negative statements are checked
# by MixedFour.lean independently of the Python search.
EXAMPLES = [
    ((), 44_459_078_161),
    (("II",), 75_474_577_921),
    (("I",), 10_338_499_921),
    (("II", "I"), 14_607_967_081),
]


if __name__ == "__main__":
    example = Seed(6, 3)
    print(f"t = {example.t:,}")
    for mask, p in EXAMPLES:
        c, modulus = progression([(example, mask)])
        if p % modulus != c:
            raise ArithmeticError("prime outside its prescribed class")
        print(f"{' + '.join(mask) or 'neither'} at p = {p:,}, residue {c:,} mod {modulus:,}")
        for name, one in (("II", False), ("I", True)):
            hits = placements(p, example.t, one=one)
            if bool(hits) != (name in mask):
                raise ArithmeticError("unexpected test result")
            if hits:
                print(f"  {name} from {len(hits)} pairs, e.g. {hits[0].triple(p, one=one)}")
