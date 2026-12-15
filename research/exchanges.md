# Can we walk from an easy triple to a solution?

[Paper](../output/pdf/exchanges.pdf) · [Definition of a move](../ErdosStraus/Exchange.lean) · [Lean checks](../Certificates/Exchange.lean) · [Python search](exchanges.py)

Start with the triples for 1/p obtained by scaling the three sorted decompositions of 1. They are

```
(2p, 3p, 6p)      (2p, 4p, 4p)      (3p, 3p, 3p).
```

A move keeps any one denominator and replaces the other two while preserving the sum. The order of the three entries may change. We want a triple with all three entries divisible by 4. Dividing those entries by 4 then gives a solution for 4/p. Conversely, multiplying a solution for 4/p by 4 gives such a target.

## One prime where no number of moves suffices

Take p = 29,743,561. The three starting triples reach exactly **65 triples** in total. None has three entries divisible by 4. Yet

```
4/p = 1/7759190 + 1/178461366 + 1/346178911613385.
```

Multiply this triple by 4. The resulting target is isolated. Every representation of 1/p sharing even one of those entries is that same triple. [Lean proves both the closed set and isolation](../ErdosStraus/ExchangeExample.lean). This is a counterexample to the proposed way of finding a solution.

## How to certify a complete list of neighbors

Keep a fixed entry a. Write 1/p − 1/a in lowest terms as L/N. To solve 1/b + 1/c = L/N with b ≤ c use

```
(L b − N)(L c − N) = N².
```

The first factor must be a positive divisor d of N² no larger than N. Test whether (N + d)/L and (N + N²/d)/L are integers. This lists all pairs, including repeats. [The checker](../ErdosStraus/ExchangeCheck.lean) verifies divisors and completions for each retained entry. Once all completions lie inside the proposed set, a longer path cannot leave it.

In this example the numbers of new triples at successive distances are 3, 10, 12, 32 and 8. Expanding the last eight adds nothing. There are 104 different retained entries to check.

## Short paths and other primes

For primes congruent to 1 or 49 modulo 120 the paper gives an exact criterion for a path of length three. No shorter path succeeds. A three-step path exists exactly when

```
((p + 3)/4) ((3p + 1)/4)
```

has a prime factor congruent to 2 modulo 3. The paper also argues that almost all primes have many isolated targets of each type. A prime can have both a reachable target and many isolated ones. The general path criterion and the estimate over primes are paper arguments. The extension of the closed example to infinitely many primes assumes a case of Dickson's conjecture.

## Reproduce

```sh
python3 -B -m research.exchanges --closure
python3 -B -m unittest test_exchanges
lake env lean Certificates/Exchange.lean
uv run --with sympy python -B -m research.exchanges --table
uv run --with sympy python -B -m research.exchanges --symbolic
uv run --with sympy python -B -m research.exchange_certificate > /tmp/exchange-example.lean
cmp /tmp/exchange-example.lean ErdosStraus/ExchangeExample.lean
```

The first command uses trial division on the factors needed by this example. SymPy is only needed for the additional checks and regeneration. The certificate itself can be checked with Lean alone after building the library.
