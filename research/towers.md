# One prime, all positive exponents

[Paper](../output/pdf/towers.pdf) · [Lean statement](../ErdosStraus/Tower.lean) · [Density theorem](../ErdosStraus/TowerDensity.lean) · [Certificates](../Certificates/Towers.lean) · [Example generator](towers.py)

Pick any positive integers M and K. For almost every prime p there are K strictly increasing triples for **every** fraction m/pⁿ with 1 ≤ m ≤ M and n ≥ 1. All these choices can be made together. Remove every factor of p from every denominator. No two integers left over are equal, even across different exponents or different numerators.

“Almost every” means that the proportion of primes without such a collection tends to zero as the counting limit grows. M and K are fixed before taking that limit. In every fixed reduced residue class, the proportion also tends to one. An infinite exceptional set is still possible.

## Why separation matters

If a triple works for 4/p, multiplying every entry by p gives one for 4/p². Stripping powers of p would recover all the old entries. The new collection forbids even one such coincidence between its chosen entries. Other solutions outside the collection can still share them.

Here is a small example with p = 6,899. For 2/p the denominators and their stripped values are

```
denominators        3,476     455,334    71,942,772
after stripping     3,476          66        10,428
```

With the same p we get a triple for each of 1/pⁿ and 2/pⁿ, for every n ≥ 1. The divisors that generate the rows are 131 at n = 1 and at even n, and 79 at odd n ≥ 3. Each divides 3p + 1 = 20,698.

## How two divisors can cover infinitely many powers

Choose a common multiple L of 1 through M and an integer v > L. Put D = vp + 1. To produce one row for exponent n, let X = 1 at n = 1, and X = pⁿ at n ≥ 2. Choose a positive divisor q of D with

```
2L(v + 1) < q,      Lq + 1 < p,
X + q ≡ 0 mod vL,   q ≡ 1 mod (2vL + 1).
```

For every m dividing L, define

```
a = (X + q)/m          b = aD/(vq)          c = vb.
```

All are integers because v divides a and q divides D. The identity p/b + 1/c = q/a gives the two rows below.

| Exponent | Denominators in increasing order | Parts with all factors of p removed |
| --- | --- | --- |
| n = 1 | b, pa, pc | b, a, c |
| n ≥ 2 | a, p^(n−1)b, pⁿc | a, b, c |

At n = 1, multiply the sum of reciprocals by p. It becomes (q + 1)/a = m. At n ≥ 2, multiply by pⁿ instead. The result is (pⁿ + q)/a = m.

The q conditions depend on the exponent through just **one remainder**, X modulo vL. Once we have K choices for each remainder in the cycle, we can reuse those divisors forever. At p = 6,899, L = 2 and v = 3, the powers alternate between 5 and 1 modulo 6. At p = 353 the same construction supplies q = 53 for the first two exponents and runs out at the third. This method alone makes no assertion of nonexistence there.

## Why no part repeats

* [Ordering and prime factors](../ErdosStraus/TowerRow.lean) follow from q dividing D, the size bounds, and the two identities for the sums.
* [Different exponents](../ErdosStraus/TowerRange.lean) occupy disjoint intervals. Every stripped part at n is smaller than p^(n+1)/L. Every stripped part at n ≥ 2 is at least pⁿ/L. At the same exponent every chosen a lies below every chosen b and c.
* [Different numerators and columns](../ErdosStraus/TowerRecover.lean) can be recovered from the entries. Write s = L/m. At n = 1, La = s(1 + q) determines 2s modulo 2vL + 1, hence s. At n ≥ 2, La modulo p gives sq exactly, and reducing that modulo 2vL + 1 gives s. For a part b or c, divide it by (p + 1/v)/L. The resulting rational number is t(1 + X/q), with t = s or vs. At n = 1 its integer part is t. At n ≥ 2 its residue modulo p is t, since p does not divide q. The two ranges of t are disjoint. Once t is known, q is determined.
* [Combining the cases](../ErdosStraus/TowerUnique.lean) shows that one part recovers the exponent, numerator, divisor and column.

## Why it works at almost every prime

For p > vL, each needed remainder X is coprime to vL. For any fixed such remainder, the two congruences for q give a reduced residue class by the Chinese remainder theorem. We can take q prime. The reciprocals of those primes have divergent sum, even if we start above the lower cutoff.

Each fixed q requires p to lie in one reduced residue class modulo q, of relative density 1/(q−1) among primes. Two distinct q give independent conditions in the limit by the prime number theorem in fixed progressions. The [finite variance proof](../ErdosStraus/TowerSupply.lean) takes a finite collection with arbitrarily large expected count. Its variance is at most its mean in the limit, so the proportion with fewer than K hits can be made arbitrarily small. The size condition Lq + 1 < p eventually holds throughout each fixed collection.

Finally [take the union of the exceptional sets](../ErdosStraus/TowerDensity.lean) over the finitely many reduced remainders modulo vL. This handles every exponent simultaneously. The proof gives no uniform threshold as M or K grows.

[The paper](../output/pdf/towers.pdf) goes further. It proposes a simultaneous lower bound of order (log p)(log log p)²/m for almost all primes, for every m up to (log p)^(1/50). It uses many linear expressions vp + u and estimates their joint behavior. The paper also gives a larger count along a sequence in any fixed reduced progression. The growing ranges and estimates have not been verified in Lean.

## A concrete prime in a remaining class

[Lean checks](../ErdosStraus/TowerExample.lean) p = 1,381,949,587,201, congruent to 1 modulo 840. Take L = 12 and v = 13. Both q = 536,483 and q = 2,391,947 divide 13p + 1. They are −1 modulo 156 and 1 modulo 313. Since p is 1 modulo 156, both q work at every exponent. This gives two triples at each of the four numerators 1, 2, 3 and 4, with no stripped denominator reused.

```sh
python3 -B -m research.towers 6899 2
python3 -B -m research.towers 6899 2 --numerator 1 --exponent 3
python3 -B -m research.towers 1381949587201 4
python3 -B -m unittest -v test_towers
lake env lean Certificates/Towers.lean
```

The generator checks a finite set of divisors and the remainder cycle. It uses exact arithmetic, with optional SymPy factorization. The [tests](../test_towers.py) check the original fraction sums and distinctness over sample exponents. The infinite assertions use the Lean proofs.

## How this fits with the other results

[The fixed-base theorem](powers.md) applies to **every** integer base B ≥ 2 once the exponent is sufficiently large. Here we get **every exponent starting at one** on a set of primes of relative density one. The basic algebra is related to [Bello-Hernández, Benito and Fernández, Proposition 2](https://arxiv.org/pdf/2606.10922#page=2). Neither quantifier pattern supplies a solution for a given exceptional prime at exponent one.
