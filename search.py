"""Search small Erdős–Straus instances with exact integer arithmetic."""

import argparse
from math import isqrt


def small_factors_of_square(b):
    """Enumerate each divisor d of b² with d ≤ b, including b itself."""
    factors = [1]
    rest = b
    p = 2
    while p <= isqrt(rest):
        exponent = 0
        while rest % p == 0:
            rest //= p
            exponent += 1
        if exponent:
            factors = [d * p**i for d in factors for i in range(2 * exponent + 1)
                       if d * p**i <= b]
        p += 1 if p == 2 else 2
    if rest > 1:
        factors = [d * q for d in factors for q in (1, rest, rest**2) if d * q <= b]
    return factors


def solutions_at(n, x):
    """Yield (y, z, d, e) for all solutions with this x and x ≤ y ≤ z."""
    a, b = 4 * x - n, n * x
    if a <= 0:
        return
    for d in small_factors_of_square(b):
        if (b + d) % a:
            continue
        e = b**2 // d
        y, z = (b + d) // a, (b + e) // a
        if (b + e) % a == 0 and x <= y:
            assert 4 * x * y * z == n * (y * z + x * z + x * y)
            yield y, z, d, e


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--lean", action="store_true", help="emit a standalone Lean proof")
    args = parser.parse_args()
    n = args.n
    if n < 2:
        parser.error("n must be at least 2")
    # With sorted denominators, 1/x < 4/n ≤ 3/x.
    for x in range(n // 4 + 1, 3 * n // 4 + 1):
        a = 4 * x - n
        hits = list(solutions_at(n, x))
        if not args.lean:
            print(f"x = {x}, a = {a}, matches = {len(hits)}")
        if not hits:
            continue
        # Prefer the simple d = n construction when available.
        y, z, d, e = min(hits, key=lambda h: (h[2] != n, h[1]))
        if args.lean:
            print(f"""import ErdosStraus

example : ErdosStraus.Solvable {n} :=
  ErdosStraus.of_factor_pair (x := {x}) (a := {a}) (d := {d}) (e := {e})
    (y := {y}) (z := {z}) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)""")
        else:
            print(f"d = {d}, e = {e}")
            print(f"4/{n} = 1/{x} + 1/{y} + 1/{z}")
        return
    raise SystemExit("No solution found. Independently check the search before drawing conclusions.")


if __name__ == "__main__":
    main()
