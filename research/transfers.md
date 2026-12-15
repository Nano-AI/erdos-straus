# When do the two types share a product?

[Exact criteria](../output/pdf/transfers.pdf) · [Counting different factorizations](../output/pdf/mixed.pdf) · [A sieve for shared products](../output/pdf/sparse.pdf) · [Lean checks](../Certificates/Transfers.lean) · [Examples](transfers.py)

A prime can have solutions of both types and **no product in common**. At p = 2,521 the following are two representations of 4/p.

| Type | Denominators in increasing order | Normalized product |
| --- | --- | --- |
| II | 638, 55,462, 804,199 | 58 |
| I | 652, 18,908, 23,833,534 | 29 |

To read the last column, divide each multiple of p by p. Then divide all three entries by their common gcd. Take the entry that had the unique divisibility status in the original triple. In the first row that is the ordinary entry, 638. After the two operations it becomes 58. In the second row start with the unique multiple of p.

Lean verifies [the failure of sharing at 2,521](../ErdosStraus/MixedSeparate.lean). The [search equivalence](../ErdosStraus/MixedSearch.lean) bounds the whole search. The proof uses no assumption about how far a heuristic usually needs to run.

## What we have to find

Fix a prime p ≡ 1 modulo 4. A solution has exactly one multiple of p (Type I) or exactly two (Type II). Pick coprime positive integers b,c, set t = bc, and choose a positive divisor h of b+c. Put a = (b+c)/h.

| Type | Test | Scale g | Entries, with the distinguished one first |
| --- | --- | --- | --- |
| II | 4t divides p+h | (p+h)/(4t) | gt, pgab, pgac |
| I | 4t divides 1+ph | (1+ph)/(4t) | pgt, gab, gac |

[Lean proves both directions](../ErdosStraus/PlacementEquation.lean). Erdős–Straus asks for **one success in either row**. Requiring both rows to succeed at a common t is a stronger demand. The index t here differs from the small scaled denominator in [the split construction](construction.md) and from the parameter d in [the two consecutive tests](products.md).

The [sign restriction](../ErdosStraus/PlacementSign.lean) says that t is always a quadratic nonresidue modulo p. Also, b+c ≤ t+1, so a Type II hit requires 3t ≤ p+1. At 2,521 the three possible Type II products are 58, 318 and 644. The Type I products up to 840 are 29 and 326. Larger Type I products cannot meet the Type II list.

## Keeping the factors, then changing them

If both rows use the **same b,c**, even with different choices of h allowed, a [descent](../ErdosStraus/PlacementVieta.lean) forces the two h values to agree. Such a pair exists exactly when p+1 has a divisor congruent to 3 modulo 4. This recovers the classical sufficient condition attributed to Obláth in [Dahan, Theorem 3.1](https://arxiv.org/pdf/2608.24035v2). It is also necessary for a target with a merely integral complementary quotient. [Lean checks this stronger necessity](../ErdosStraus/PlacementUnique.lean).

If the **product alone** must agree, more primes qualify. At p = 391,441 the prime factors of p+1 are 2, 17, 29 and 397. None is 3 modulo 4. Yet t = 1,748 works in both placements.

| Type | Factors | Divisor of their sum | Scale |
| --- | --- | --- | --- |
| II | 19 × 92 | 111 | 56 |
| I | 4 × 437 | 63 | 3,527 |

The [example](../ErdosStraus/MixedExample.lean) verifies primality, both hits and the absence of the classical divisor. In both examples, the test for an individual t is short. The Type II shift is the least positive residue of −p modulo 4t. For Type I use the least positive residue of −1/p there, with division understood as modular inversion. Each residue must divide the sum of some pair of coprime factors of t. Lean computes the Type I cofactor by reducing −p(b+c) instead.

## How many different factorizations can matter?

Write bc = de = t, h dividing b+c and k dividing d+e. The two tests imply hk = 1+Lt for a positive multiple L of 4. Order the factors so b ≤ c, d ≤ e and b < d, swapping the two pairs if necessary. Write a = (b+c)/h, f = (d+e)/k and A = af.

The [arithmetic proof](../ErdosStraus/Mixed.lean) starts from

    Abd(1+Lt) = (b²+t)(d²+t),       ALbd < 4t.

The difference b²d² − Abd is divisible by t. It cannot be negative since Abd < t. Equality would give A = bd even though A and t are coprime and d > 1 divides t. Thus j = (b²d² − Abd)/t is a positive integer.

* When d³ ≥ t, record baL, which is at most 4t^(2/3). Its divisors determine b,a and then L. Next choose h dividing Lb²−1. This determines c, t and k, and the divisor d of t finishes the reconstruction.
* When d³ < t, record bj, which is at most t^(2/3). Choose b dividing bj and d dividing b²+j. The identity (b²+j)(d²+j) = Abd(1+jL) leaves a divisor choice for A. Now t is determined, and h dividing b+c recovers the remaining parameters.

Each divisor choice costs at most a fixed polynomial's divisor count. [Lean proves injectivity](../ErdosStraus/MixedRecover.lean) and [the full bound](../ErdosStraus/MixedCount.lean) on the number N(T) of ordered rows with t ≤ T, even allowing all L ≥ 4. For every positive integer k there is a constant C such that

    N(T)^(3k) ≤ C T^(2k+1)     for every T ≥ 1.

Equivalently, the exponent on T in an upper bound for N(T) can be made arbitrarily close to 2/3 from above. The [longer counting paper](../output/pdf/mixed.pdf) gives 3/5 and then 11/19 in place of 2/3 using additional arguments outside Lean.

## The prime-counting step

Consider primes p ≡ 1 modulo 840 for which p+1 has no prime factor congruent to 3 modulo 4. The [sieve paper](../output/pdf/sparse.pdf) gives two results on this restricted family. For every fixed K, a positive lower proportion have no shared product at all, even with K solutions of each type using distinct denominators. Another positive lower proportion have at least K shared products from different factorizations.

The count alone does not prove this. The paper uses a half-dimensional sieve to retain enough primes after constraining the small quadratic residues. Small products are then excluded by the sign restriction. A separate upper sieve bounds how many of these primes can lie in the remaining sparse list of progressions. For the opposite result a polynomial family supplies compatible products. Lean checks that construction. The analytic estimates are paper proofs.

## Which outcomes can we prescribe?

At the same product t = 26,463,737 = 41 × 281 × 2,297, the following primes all leave remainder 1 modulo 840. [Lean checks](../ErdosStraus/MixedFour.lean) the four primality certificates and both outcomes in every row. The counts of factorizations come from [the Python example](patterns.py).

| p | Type II | Type I |
| --- | --- | --- |
| 44,459,078,161 | none | none |
| 75,474,577,921 | 4 pairs | none |
| 10,338,499,921 | none | 4 pairs |
| 14,607,967,081 | 1 pair | 1 pair |

The first row rules out **this product only**. At other products 4/p still has solutions.

The [general theorem](../ErdosStraus/MixedCRT.lean) begins with any reduced prime progression forcing p ≡ 1 modulo 4. Choose K and a lower bound B. We can find K pairwise coprime products whose prime factors all exceed B. Fix this list. For any assignment of the four outcomes to its members, we can then give a reduced subprogression on which the assignment is exact. The subprogressions share a modulus. The theorem chooses the products. It makes no such promise for an arbitrary list supplied in advance.

### How the four choices work

Choose an even a ≥ 2 and form

    s = a² + a − 1            u = (a+1)s − a
    L = (a+2)²                r = a²L − a − 1
    t = rsu                   h = (rs+u)/a           k = (ru+s)/a.

[The polynomial identities](../ErdosStraus/MixedSeed.lean) give hk = 1+Lt with 4 dividing L. For the one-sided options take q ≡ 3 modulo 4 dividing a and put z = t+(t+1)/q. Since t ≡ −1 modulo a, we have qz = 1+(q+1)t and t+1 < z < 4t. No sum of two factors of t can reach z.

| Residue of p modulo 4t | Why it works |
| --- | --- |
| −h | h divides rs+u, and its inverse k divides ru+s |
| 1 | both candidate divisors are 4t−1 |
| −q | q divides 1+t for Type II, while Type I requires z |
| −z | q divides 1+t for Type I, while Type II requires z |

For the four examples take a = 6 and q = 3. In the general proof we arrange that each new a is divisible by all earlier products and the initial modulus. This makes t coprime to them. Two further conditions, 7 and q−1 dividing a, keep p+1 coprime to t for every choice. The example checks coprimality directly.

### How many other solutions remain?

The [packing theorem](../ErdosStraus/MixedPacking.lean) selects one representation for every successful test at every sufficiently large prime in its class. Their entries remain distinct after removing all factors of p. The bound on p is uniform over the assignments on the chosen list.

[The density theorem](../ErdosStraus/MixedDensity.lean) goes further. Fix any A, J and D. For almost every prime in each chosen subprogression, we can also take J solutions for each m/pⁿ with 1 ≤ m ≤ A and **every n ≥ 1** at once. Their parts prime to p avoid all selected entries after stripping p and any D additional values specified after seeing p. There are no repeats across this infinite collection. [Removing one index per forbidden value](../ErdosStraus/TowerAvoid.lean) suffices, because an entry determines all its indices. The limiting fraction among all primes is 1/φ(P) for the joint event **inside the chosen class modulo P**. Other classes can realize the same pattern.

For lists growing with X, the [sieve paper](../output/pdf/sparse.pdf) gives a common list of length at least a constant times log X / log log X on which each pattern occurs at ≥ X^(1−ε) primes up to X, for fixed 0 < ε < 1 and large X. The [spacing argument](../output/pdf/spacing.pdf) bounds the length of such a list by (9ε/28 + o(1)) log X / log log X. Those quantitative claims are paper proofs. No priority claim is made.

## Reproduce

Run from the repository root.

```sh
lake build
lake env lean Certificates/Transfers.lean
python3 -B -m research.transfers
python3 -B -m research.patterns
python3 -B -m unittest -v test_transfers
```

The [tests](../test_transfers.py) compare representations found by factoring the two-term remainder with the shapes above. They check both encodings, the four prime examples and all 16 assignments on two products. The test on the combined modulus uses arbitrary integers in reduced classes to check the residue arithmetic. Primality is required when interpreting these as prime examples.
