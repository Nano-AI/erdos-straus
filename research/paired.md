# One divisor gives both types of solution

**For any B and K there are arbitrarily large primes p congruent to 1 modulo 840 for which the first B choices of t fail, yet K later choices yield 2K solutions using 6K different denominators.** Lean verifies this as [six_per_pair_after_misses](../ErdosStraus/PairedCount.lean). Here t is the index in the [scaled denominator construction](construction.md). Other searches could succeed immediately on the same primes.

The [article](../output/pdf/paired-primes.pdf) and [fraction statement in Lean](../ErdosStraus/PairedTheorem.lean) strengthen this formulation. One reduced progression works above a fixed threshold. Every representation with denominators x, pt, pu on these primes has t and u greater than B, even without a strict ordering assumption. See [the verification guide](../article/README.md) for the scope of the formal checks.

[Dahan, Theorems 3.9 and 3.14 and Corollary 3.15](https://arxiv.org/pdf/2608.24035v2#page=15) give both types from the same divisor in the case used below. [Dahan, Theorem 9.7(a)](https://arxiv.org/pdf/2611.08717#page=80) also gives a lower bound for Type II witness sizes. The article studies the joint requirement of a delay and 6K distinct denominators, without claiming priority.

The main lesson is that a long wait for the first success in this construction can coexist with many solutions. The proof selects primes to have suitable divisors. Proving existence for an arbitrary prime remains open here.

## How the pairing works

A Type I solution has exactly one denominator divisible by p. A Type II solution has two. Start with the Type II parameters from [Trybushnyi, Lemma 2.1](https://arxiv.org/pdf/2611.14167v2#page=6) at numerator 4. Let a, c, d be positive integers, set t = acd, and suppose

```
q = 4t − 1 < p,     q b = pc + a,     p = 4ac k + 1.
```

The last equation is the extra condition for this pairing. Set e = d+k. The two triples are

```
Type II    (x, y, z) = (abd, p acd, p bcd)
Type I     (X, Y, Z) = (ace,   abe, p bce).
```

The first identity follows by multiplying the unit fraction equation by p abcd. The second follows by multiplying by p abce. The resulting equalities are

```
4acdb = pc + a + b
4aceb = (p + q)b = p(b+c) + a.
```

Here b > c since q < p. Also a < p, so p cannot divide b, and 4ace = p+q rules out p dividing ace. For Type II, x < p follows from 4cx = pc+a+b and b < pc. Equality of the other two entries would give a = b, hence pc = (q−1)a, impossible since both factors on the right lie strictly between 0 and p. Swap y and z if b < a.

[Paired.lean](../ErdosStraus/Paired.lean) checks the formulas and divisibilities. In particular, every successful split with `4t | p−1` has a companion. Indeed [the split equivalence](../ErdosStraus/SplitClasses.lean) provides a and c with `ac | t`, so `4ac | p−1`. The companion starts at `X = (p−1)/4 + t`.

## Exactly when the choices 2 and 3 work

Take p prime with `p ≡ 1 mod 24`. The choices (a,c) = (2,3) and (3,2) lead respectively to `n = 3p+2` and `n = 2p+3`. In either case n is 5 modulo 24. We need a divisor q of n congruent to 23 modulo 24. Its cofactor b is then 19 modulo 24, so q < p automatically.

For any positive n congruent to 5 modulo 24, such a divisor exists **unless all prime factors of n lie in one of the following sets of residues modulo 24**.

```
A = {1, 5,  7, 11}
B = {1, 5, 13, 17}
```

Each set is closed under multiplication and excludes 23. Conversely, a prime factor with residue 23 works directly. A factor with residue 19 has complementary factor of residue 23 since 5·19 ≡ 23. In the remaining case, failure of both restrictions supplies a prime with residue 7 or 11 and a different prime with residue 13 or 17. Their product is 19 or 23 modulo 24, so it or its complement works. [PairedResidues.lean](../ErdosStraus/PairedResidues.lean) verifies this equivalence and its application to both choices.

**Limit of the test.** At p = 1201 both restrictions can occur on different numbers.

```
2p + 3 = 2405 = 5·13·37    (all in B)
3p + 2 = 3605 = 5·7·103    (all in A)
```

Yet t = 8 gives (310, 9608, 1489240), one of [11 solutions](counting.md). Thus failure of both choices leaves room for other parameters.

## Why the denominators never repeat in the family

Use (a,c) = (2,3), write n = 3p+2, and consider every qualifying q at most Q with p > 4Q². Then d = (q+1)/24, e = (p+q)/24 and b = n/q. The following expressions are in strictly increasing order, even if each line uses a different qualifying divisor.

```
24X = 6(p+q)
24x = 2(n+b)
24y = 6p(q+1)
24Y = 2(n+pb)
24z = 3p(n+b)
24Z = 3p(n+pb)
```

Indeed, 23 ≤ q ≤ Q gives 12Q < b < p. For the first comparison use 3q < b, and for the next use x < p ≤ y. For y < Y use 3(q+1) < b. For Y < z use 2(n+p²) < 3pn. For the last comparison any b is smaller than p times any other cofactor. Each expression is strictly monotone in q because b = n/q strictly decreases. Thus K choices give 6K distinct integers. [PairedRanges.lean](../ErdosStraus/PairedRanges.lean) verifies the scaling, inequalities and disjointness of the six entries across rows.

## Constructing the primes

Set `L = (4B+840)!`, `R = 24L−1` and `Q = R^(2K+1)`. Require

```
p ≡ 1 mod L,     p ≡ (Q−2)/3 mod Q.
```

The second residue is integral since Q ≡ 23 modulo 24. It is coprime to Q since Q is odd. The moduli are coprime, so the Chinese remainder theorem and Dirichlet's theorem give primes above any threshold, in particular above 4Q³. For j from 1 through B, the congruence p ≡ 1 modulo 4j−1 rules out a split by [the two remainders](construction.md#why-no-fixed-t-limit-works). The odd powers R, R³, …, R^(2K−1) divide Q and hence 3p+2. Each is 23 modulo 24 and gives its own pair with t = (q+1)/4 > B.

[PairedFamily.lean](../ErdosStraus/PairedFamily.lean) proves `many_paired_after_misses` using Mathlib's Dirichlet theorem. Its conclusion includes K increasing paired indices, their divisors and cofactors, and disjoint scaled rows. [PairedCount.lean](../ErdosStraus/PairedCount.lean) removes the factor of 24, verifies the two equations for each pair, and proves that the union of all K sets of denominators has cardinality 6K.

## Quantitative version on paper

For infinitely many primes p ≡ 1 modulo 840, the first successful t is of order log p and there are at least `exp(c log p / log log p)` pairs using entirely distinct denominators, for some absolute c > 0.

For large B take all primes 23 modulo 24 in (5B,10B]. By the [prime number theorem for fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2) their number m is of order B/log B. Their product Q has log Q of order B. Set `L = 2^h lcm(840,1,…,4B)` with h the least nonnegative integer making L > 4Q³. The [elementary lcm bound](construction.md#consequence-for-growth) gives log L = O(B). Every prime factor of Q exceeds 4B, so L and Q are coprime.

Take the least prime with `p ≡ 1 mod L` and `3p ≡ −2 mod Q`. The class is a unit modulo LQ, since Q is coprime to 6. Then p > L, and [Linnik's theorem](https://arxiv.org/abs/0906.2749) gives log p = O(log(LQ)) = O(B). Hence log p is of order B. All t through B fail, and a single prime factor q of Q already gives a hit with t ≤ (10B+1)/4. Each odd-sized subset of the m primes gives a distinct divisor 23 modulo 24 by unique factorization. This gives 2^(m−1) pairs, as claimed. The primes p are unbounded since p > 4Q³.

## Reproduce

```sh
lake build
lake env lean Certificates/PairedPrime.lean
python3 -B -m research.paired
```

[The certificates](../Certificates/PairedPrime.lean) prove that 19385512430815383652801 is prime, has no first product hit from p+1, and first succeeds at t = 12 with both types. They also verify primality and four paired indices for 963889519870742275573963201. [The script](paired.py) constructs that second prime from congruences, uses q = 47, 71, 167 and 557279, checks all eight equations by integer multiplication and counts 24 distinct denominators. The asymptotic argument above uses external analytic results and has not been formalized here.
