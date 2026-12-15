# What changes when we raise the denominator to a power?

[Fixed-base paper](../output/pdf/powers.pdf) · [Prime bases and lower exponents](../output/pdf/descent.pdf) · [Lean checks](../Certificates/Powers.lean) · [Example generator](powers.py)

For every integer base B ≥ 2 and every positive numerator m, the fraction m/Bⁿ has many strictly ordered representations once n is large enough. **The threshold depends on B and m.** Taking B = p therefore says nothing by itself about exponent one, which is where the conjecture needs a solution for every prime.

[A different construction](towers.md) reaches every positive exponent, including the first, for a set of prime bases of relative density one. It also separates all three stripped parts inside each triple.

## Start with one divisor

At 4/25 choose D = 5, L = 5 so that LD = 25. The divisor k = 3 of D+1 has the additional property that 25+k is divisible by 4. Set a = (25+3)/4 = 7 and f = a(D+1)/3 = 14. This gives

```
4/25 = 1/7 + 1/70 + 1/350.
```

In general write m/N = A/P in lowest terms and P = LD. For every positive divisor k of D+1 with A dividing P+k, let

```
a = (P+k)/A       c = (D+1)/k       f = ac
x = a             y = Lf            z = Pf.
```

The last two reciprocals add to (D+1)/(Pf) = k/(Pa). Adding 1/a gives A/P. This is a specialization of the identity in [Bello-Hernández, Benito and Fernández, Proposition 2, equation (4)](https://arxiv.org/pdf/2606.10922#page=2), with the corresponding scaling of denominators.

If b > 1 divides both L and D, then a, c and f are coprime to b. The three column positions have different exponents of any prime dividing b. Within each column, a increases strictly with k while f decreases strictly, since A f = P c + D + 1. Hence every new k gives three previously unused denominators.

## What Lean verifies

* [superpolynomial](../ErdosStraus/PowerTheorem.lean) gives at least nᵏ triples for every sufficiently large n, for each fixed nonnegative integer k. All 3nᵏ denominators are different and every first denominator is coprime to B.
* [uniform_at_multiples](../ErdosStraus/PowerReserve.lean) gives the stronger explicit count below for m/N at **every positive N divisible by Bⁿ**, with the same threshold for all such N.
* [simultaneous_powers](../ErdosStraus/PowerSimultaneous.lean) makes the choices for the pure powers at once. Delete every factor belonging to a prime divisor of B from each denominator. Two different chosen triples, even from different exponents, still have disjoint sets of resulting integers. Inside one triple the last two give the same integer f. The first gives a.

The explicit count, with all divisions rounded down, is

```
u = floor(log₂ n)
a = 1 + floor(log₂ u)
k = floor(u / a) − 3
K = 2^(2^k).
```

Here k counts prime choices and a is a logarithm. These letters are local to the estimate. The claim is for all n above a threshold, with no upper cutoff. [Pack](../ErdosStraus/PowerConstruction.lean) records the distinctness, ordering and equations. [Across](../ErdosStraus/PowerCores.lean) records the additional condition between triples. The proofs do not require the three denominators in a triple to have gcd one.

## Where the two exponentials come from

1. Extract repeated square roots, writing B = bʰ for a nonsquare b, and cancel common factors in m/N. For large n, b divides P and is coprime to A. A [quadratic character argument](../ErdosStraus/PowerTwist.lean) and [Dirichlet's theorem](../ErdosStraus/PowerSeed.lean) supply an odd prime r congruent to −P modulo A with b a nonsquare modulo r. Taking s = (r−1)/2 gives r dividing bˢ+1. There are finitely many reduced numerators and residues, so one upper bound on s works for all relevant N.
2. Take D = (bˢ)ᴹ with M odd. The choices of M in [PowerSubsets](../ErdosStraus/PowerSubsets.lean) have many divisors e. Each is 5 times a power of 3 times a subproduct of distinct odd primes. Chebyshev's lower bound supplies enough small primes. The common factor ensures the multiplicative-order test works even for the empty subproduct.
3. [PowerDivisors](../ErdosStraus/PowerDivisors.lean) gives a different prime divisor of D+1 for each such e. Its multiplicative order for bˢ is exactly 2e. Thus the first collection of prime choices gives exponentially many *new primes*.
4. Take subproducts of these new primes. [PowerProducts](../ErdosStraus/PowerProducts.lean) gives a lower bound for the number in any attained residue, including 1. Each step either introduces a residue or at least doubles the smallest nonempty count. There are only finitely many introductions. Multiplication by r gives the desired residue −P. This second collection of choices produces the second exponential.

For the simultaneous claim, write D = bᵈ. The identity A f − 1 = bᵈ(Lc+1) recovers d, since b divides L. It then recovers Pc, and c is coprime to b. This determines the exponent n and the original choice k. The inequalities P < A a < 2P separate first entries at different exponents. Taking the subproducts congruent to one at an extra fixed power of b prevents a first entry from coinciding with a later stripped entry. See [the recovery proof](../ErdosStraus/PowerCores.lean).

## Why direct descent can fail

There are two different quantifiers here. The Lean theorem compares members of our chosen collection. The [fixed-base paper](../output/pdf/powers.pdf) also compares some chosen triples against **every** solution for m/Bʲ up to roughly half the exponent. The [prime-base paper](../output/pdf/descent.pdf) treats a fixed n ≥ 2 as p varies. For almost every prime p it constructs at least a constant times (log p)³ triples at 4/pⁿ avoiding every solution at each smaller positive exponent. Those stronger exclusions are paper arguments.

For instance, 4/4201 has 20 sorted solutions. A triple at the square is

```
a = 4,412,103        b = 1,685,423,346
(a, 4201 b, 4201² b).
```

Neither a nor b appears after stripping all factors of 4201 from any denominator in those 20 triples. [The tests](../test_powers.py) compare the full lists at 4201 and 2521. This rules out reusing individual denominators from those examples by changing the power of p. Many other square solutions do come from scaling.

## Reproduce

```sh
lake build
lake env lean Certificates/Powers.lean
python3 -B -m research.powers 4 5 2
python3 -B -m research.powers 4 5 10 --split 9
python3 -B -m research.powers 12 36 4 --cofactor 7 --split 2
python3 -B -m unittest -v test_powers
```

The second example gives eight triples with 24 distinct denominators. The third uses a square base and cancels factors from the numerator. The default searches for one auxiliary prime. With `--split d` the program factors bᵈ+1, which can be slow. An empty result at a particular split has no implication for other splits.
