# One divisor test that has not failed yet

**Status.** The test below is sufficient for a solution, and Lean proves exactly which solutions it finds. Lean checks that every odd prime below 100,000 passes. A separate C search finds no failure among primes below 100,000,000. Whether every prime passes is open, and it is a stronger statement than Erdős–Straus. We have not checked the literature for this family, so priority is unknown.

[Lean proof](../ErdosStraus/Nested.lean) · [Search program](../nested_search.c)

## The test

For a positive integer n, look for g ≥ 1 such that the least positive residue k of −n modulo 4g divides 4g+1. Put

```
h = (4g+1)/k      a = (n+k)/(4g)      c = ha − 1.
```

Then `4/n = 1/(ga) + 1/(gac) + 1/(ngc)`. The first denominator divides the second. `Test.solvable` proves this for every positive n.

**Example.** For n = 409 take g = 26. Then −409 ≡ 7 modulo 104 and 7 divides 105. So h = 15, a = 4, c = 59 and

```
4/409 = 1/104 + 1/6136 + 1/627406.
```

## Exactly which solutions it finds

For an odd prime p, `test_iff` proves that p passes the test exactly when 4/p has a solution `1/x + 1/(xc) + 1/Z` with p not dividing xc. These are the solutions with one multiple of p in which one of the other two denominators divides the other.

Primes congruent to 3 modulo 4 pass with k = 1. The content is in the primes congruent to 1 modulo 4.

## What the searches show

| Range | Method | Failures |
|---|---|---|
| odd primes below 100,000 | Lean theorem `below`, checked by the kernel | 0 |
| primes 1 modulo 4 below 100,000,000 | `nested_search.c`, outside Lean | 0 |

The least g averages about 21 but has no small bound. At p = 35,408,521 the first success is g = 180,657.

Two closely related tests do fail. Each restricts the general solution in the same way, by fixing one parameter to 1.

| Restricted family | First failures |
|---|---|
| two multiples of p, with p = 4gbc − b − c | 409, 577, 5569, 9601 and 10 more below 20,000,000 |
| two multiples of p, one dividing the other | 193, 2521, 66529 |

These primes all have solutions elsewhere. The failures were found by exhaustive search outside Lean.

## What this does not show

A search to any bound proves nothing about larger primes. The test is one of the classical covering families, so it faces the same obstacle as every other test here. For a prime congruent to 1 modulo a large factorial, every small g fails, and success has to come from the factorization of a specific number near p. Nothing we have forces that.

The useful point is narrower. If the conjecture "every odd prime passes this test" is true, it replaces a search over three parameters with a search over one.
