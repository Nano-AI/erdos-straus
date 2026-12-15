# What a counterexample would force

Suppose p is a counterexample prime in one of the six classes modulo 840. Then p is 1 modulo 24. Mark a prime q with a minus sign if no square has remainder q modulo p. This sign is the Legendre symbol `(q|p) = −1`.

**Round one gives an exact restriction.** Every prime factor of

```
(p+3)(3p+1)(4p+1)
```

must be a square modulo p. A single minus sign on any factor would contradict the assumed failure. The converse also holds for failure of this one round. We proved that characterization below by hand. For later rounds the same kind of sign check can fail to distinguish a success from a miss.

## The sign shared by all four searches

Fix a positive j with `a = 4j−1 < p`. Put

```
x = (p+a)/4       Z = (pa+1)/4       N = 4pj+1
```

For an odd composite modulus, the Jacobi symbol multiplies the Legendre signs at the prime factors, including repetitions. A sign of +1 for a composite modulus need not imply a square. We use the sign rules and quadratic reciprocity from [NIST DLMF §27.9](https://dlmf.nist.gov/27.9).

Two elementary identities connect the four tests. If `4x = p+a` and d divides x², then `(d|a) = (d|p)`. For an odd prime q dividing d, this follows by swapping numerator and denominator and using `a ≡ −p mod q`. The sign from −1 cancels the sign from reciprocity since a is 3 modulo 4 and p is 1 modulo 4. If q = 2, then x is even and `a ≡ −p mod 8`, which gives the same conclusion. Multiply over q. Taking p = 1 in this identity gives the second one, `(d|4Y−1) = 1` whenever d divides Y².

1. **First denominator.** Choose u and v dividing x. A win requires `u ≡ −v` or `4uv ≡ −1` modulo a. Both force `(uv|a) = −1`, since −1 has sign −1 and v is coprime to a. Thus `(uv|p) = −1`.
2. **Multiplier.** A win gives `fg = N` with `f = 4Y−1`, `g = 4W−1` and j dividing Y². Therefore `(j|f) = 1`. Since `4pj ≡ −1 mod f`, we get `(p|f) = −1`, hence `(f|p) = −1`. Also `(g|p) = −1` because `N ≡ 1 mod p`.
3. **Last denominator.** A winning d divides Z² and satisfies `d ≡ −Z mod a`. Now `4Z ≡ 1 mod a`, so `(d|a) = −1`. The second identity with Y = Z gives `(d|pa) = 1`. Thus `(d|p) = −1`.
4. **Pair.** A win requires `(j|p) = −1` by [pair_nonresidue](../ErdosStraus/PairFilter.lean).

Every winning test therefore uses a minus-sign prime in its selected product uv, factor f, divisor d or index j. In particular it divides x, N, Z or j respectively. [Contradiction.lean](../ErdosStraus/Contradiction.lean) checks the four necessary conditions together in `depth_hit_nonresidue`.

## Why the converse works in round one

At j = 1, x and Z are 1 modulo 3. The pair route is impossible because 1 is a square. The factors of 4 removed from p+3 and 3p+1 have sign +1, since p is 1 modulo 8. If an odd prime q has sign −1 and divides the displayed product, split into three cases.

* If q divides x then `(q|3) = (q|p) = −1`. So `q ≡ 2 mod 3`, and `u = q, v = 1` win the first-denominator test.
* If q divides Z then `(q|3p) = 1` by the second identity. Thus `(q|3) = −1`. Taking `d = q` wins the last-denominator test. Indeed q is smaller than Z since they differ modulo 3.
* If q divides `N = 4p+1`, then `(q|p) = (p|q) = (−1|q)` since `4p ≡ −1 mod q`. Hence q and N/q are both 3 modulo 4. They are distinct because `4p+1 = q²` would give `p = ((q−1)/2)((q+1)/2)`, impossible for a prime p > 2. Order these two factors to win the multiplier test with j = 1.

The earlier necessity proves the other direction. This supplies an unconditional family of solutions. For instance, fix any odd prime q equal to 2 modulo 3, and take a candidate prime p for which q divides `(p+3)(3p+1)`. Then q divides x or Z, so the same congruences contradict round-one failure. Taking q = 11 covers the entire progression of primes p congruent to 1009 modulo 9240, since 1009 is 169 modulo 840 and 1009+3 is divisible by 11.

## Why a fixed list of small primes cannot finish this argument

Choose any B. There are arbitrarily large primes `p ≡ 1 mod (840 × B!)` by [the progression theorem](https://dlmf.nist.gov/27.11.E9), or directly by Mathlib's theorem `Nat.exists_prime_gt_modEq_one`. For each prime q ≤ B we have `p ≡ 1 mod 4q`, so `(q|p) = +1`. Consequently every successful test in the shift range above must use a prime larger than B. Lean verifies this statement in `unbounded_witness_primes`.

This rules out a covering argument that always exhibits a winning uv, f, d or j built from a fixed finite set of primes. It leaves open a fixed round bound with unrestricted factorizations. At `p = 3361`, for example, all primes through 7 have sign +1, yet round one succeeds with `x = 29²`.

A further consequence for any fixed first K rounds follows by taking B ≥ 4K. Here `(a|p) = (j|p) = 1`. Since `4x ≡ a`, `4Z ≡ 1` and `N ≡ 1` modulo p, x, Z and N all have positive sign. If one of these three tests works, its corresponding integer contains **at least two** prime factors larger than B with negative sign, counting multiplicities. The pair route cannot work in these rounds.

## Where the contradiction stops

Consider `p = 47,881`, `j = 43`, `a = 171`. This prime is 1 modulo both 840 and 171. In this round

```
x = 41 × 293            both primes have sign −1
N = 571 × 14423         both primes have sign −1
Z = 11 × 53 × 3511      53 and 3511 have sign −1
j = 43                  sign −1
```

All four tests still fail. The signs miss the exact required remainders. For example, the multiplier needs a divisor of N congruent to −1 modulo 172 because 43 is prime and must divide Y. Neither nontrivial factor works. [The check](contradiction.py) enumerates every eligible divisor and independently checks the project's solvers for the other tests as well. The prime itself succeeds in round one.

The gap is to force at least one **exact** winning remainder somewhere in the allowed interval, even when all the prime factors that can supply it are large. This example only refutes the proposed converse for a specified round.

Run from the project root after building the Lean dependencies.

```sh
lake env lean ErdosStraus/Contradiction.lean
python3 -B -m research.contradiction
```
