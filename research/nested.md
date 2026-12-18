# One divisor test that has not failed yet

**Status.** The test below is sufficient for a solution, and Lean proves exactly which solutions it finds. The family is known. It is the set N1 of Bello-Hernández, Benito and Fernández, ["On Egyptian fractions"](https://arxiv.org/abs/1010.2035) (2010, revised 2012). They give the identity, prove that N1 contains no perfect square, and conjecture that it contains every prime 1 modulo 4, with a check of all such primes below 10¹⁴. Elsholtz and Tao record the same family as Remark 2.5 of [arXiv:1107.1010](https://arxiv.org/abs/1107.1010) (Type I solutions with a = 1) and note that it has about log² n solutions on average. What this repository adds is machine-checked proofs, an independent recomputation, and two reformulations that we did not find in the literature (marked below). Whether every prime passes is open, and it is a stronger statement than Erdős–Straus.

[Lean: test](../ErdosStraus/Nested.lean) · [other forms](../ErdosStraus/NestedForms.lean) · [signs](../ErdosStraus/NestedSign.lean) · [density](../ErdosStraus/NestedDensity.lean) · [chains](../ErdosStraus/NestedChain.lean) · [matrices](../ErdosStraus/NestedContinuant.lean) · [coins](../ErdosStraus/NestedFrobenius.lean) · [certificate](../Certificates/Nested.lean) · [search program](../cubic_search.c)

## The test

For a positive integer n, look for g ≥ 1 such that the least positive residue k of −n modulo 4g divides 4g+1. Put

```
h = (4g+1)/k      a = (n+k)/(4g)      c = ha − 1.
```

Then `4/n = 1/(ga) + 1/(gac) + 1/(ngc)`. The first denominator divides the second. `Test.solvable` proves this for every positive n, and `Data.gcd` proves that for an odd prime the three denominators have gcd exactly g.

**Example.** For n = 409 take g = 26. Then −409 ≡ 7 modulo 104 and 7 divides 105. So h = 15, a = 4, c = 59 and

```
4/409 = 1/104 + 1/6136 + 1/627406.
```

For an odd prime p, `test_iff` proves that p passes exactly when 4/p has a solution `1/x + 1/(xc) + 1/Z` with p not dividing xc. Numbers 3 modulo 4 pass with k = 1 (`three_mod_four`). The content is in the primes 1 modulo 4.

## The same test in other words

Each line is a Lean equivalence or implication in the files linked above.

| Form | Lean | Source |
|---|---|---|
| p = hka − k − a with hk ≡ 1 mod 4 | `test_iff_cubic` | |
| hp + 1 = (ha − 1)(hk − 1), the first factor −1 mod h, the second 0 mod 4 | `test_iff_factor` | |
| for a prime: k divides p+a and 4a divides p+k | `test_iff_mutual` | Ventas, [arXiv:2605.04551](https://arxiv.org/abs/2605.04551); Dahan, [arXiv:2608.24035](https://arxiv.org/abs/2608.24035) |
| p ≡ −k modulo hk − 1, with 4 dividing hk − 1 | `test_iff_cover` | |
| two steps of division by excess ending at remainder 1, i.e. p/(4g) = a − 1/(h − 1/k) | `Test.excess`, `excess_iff_cubic` | continued fraction in Ventas |
| p is the corner of the word TᵃSTʰSTᵏS in Γ₀(4), and in Γ₁(4) when p ≡ 1 mod 4 | `test_iff_word`, `test_iff_word_one` | not found in the literature |
| p is the largest amount payable in exactly K ways with coprime coins b and c, K ≡ 2 mod 4, b ≡ 3 mod 4 | `test_iff_coins`, `largest_iff` | formula (k+1)ab − a − b: Beck and Robins, [arXiv:math/0204037](https://arxiv.org/abs/math/0204037); the link to this test was not found in the literature |

The mutual form needs p prime: `mutual_nine` shows that 9 satisfies it but fails the test. The matrix of the word is `[[ahk − a − k, −(ah − 1)], [hk − 1, −h]]` (`word_entries`), so the corner is the cubic and the lower-left entry is hk − 1.

Two further facts. Every solution of the cubic has a coordinate at most the cube root of 2p (`cubic_min`), so a complete search only needs to try each of h, k and a up to that bound. The same identity works for any numerator m in place of 4 (`general`).

## What can never pass

**Perfect squares.** If n ≡ 1 mod 4 and g is a witness, then g has Jacobi symbol −1 over n (`witness_sign`). No primality is needed. A square cannot have that, so no square passes (`Test.not_square`, `not_test_sq`). This is Lemma 7 of Bello-Hernández, Benito and Fernández. It is the same kind of reciprocity obstruction that Rickards and Stange (Duke Math. J. 174 (2025), [arXiv:2401.01860](https://arxiv.org/abs/2401.01860)) found for semigroup orbits in Γ₁(4).

**Some non-squares.** 105 is 1 mod 4, is not a square, and fails (`not_test_105`). Below 10⁷ exactly 29 non-squares n ≡ 1 mod 4 fail, and none is prime:

```
105 465 585 801 2641 2929 2961 3705 4785 4945 9529 13041 13465 14841 18825
25305 35961 60385 111969 156961 248521 698569 1116801 1126945 1243089
1618521 5233041 7288425 8332305
```

(command `cubic_search composite 10000000`). This is the same list of 29 values as in the "q-Strong Conjecture" of Bello-Hernández, Benito and Fernández, who report no further exception for n up to about 8·10¹².

## The classical sibling

The classical family p = 4Abc − b − c, with triple (Abc, pAb, pAc), lies on the same cubic H·b·c = p + b + c with 4 dividing H (`rep_of_cubic_four`, `solvable_of_cubic`, `excess_iff_cubic`). In the coin language it is K ≡ 3 mod 4 (`solvable_of_coins`). As a divisor test it asks that p+b have a divisor ≡ −1 mod 4b (`rep_of_shift`), against "p+a has a divisor ≡ −p mod 4a" for this test. When p ≡ 1 mod 4b one divisor gives both (`both_of_one_mod`).

The classical test fails at exactly fourteen primes below 10⁹ (command `cubic_search depth 1000000000`):

```
409 577 5569 9601 23929 83449 102001 329617 712321 1134241
1724209 1726201 5212561 8813281
```

The same fourteen are Proposition 3.8 of Dahan, [arXiv:2608.24035](https://arxiv.org/abs/2608.24035), for primes below 5·10⁹, with earlier credit to Xu, [arXiv:2605.23601](https://arxiv.org/abs/2605.23601). All fourteen pass the test on this page.

## How often it works

These are Lean theorems in [NestedDensity](../ErdosStraus/NestedDensity.lean), [NestedSign](../ErdosStraus/NestedSign.lean) and [NestedChain](../ErdosStraus/NestedChain.lean).

* **Almost all primes pass**, even with any fixed number K of witnesses above any fixed B (`rich_almost_all`, `almost_all`). The proof uses only witnesses with a = 1: a divisor q ≡ 3 mod 4 of p+1 passes at g = (p+q)/4 (`test_of_dvd_succ`).
* **No fixed cutoff.** For every B and K there are arbitrarily large primes 1 mod 840 that fail at every g ≤ B yet have K witnesses above B (`delay`). If p ≡ 1 mod 4g the test fails at g (`miss_of_one_mod`).
* **Witnesses are nonresidues.** For a prime p ≡ 1 mod 4 every witness g is a quadratic nonresidue modulo p (`witness_nonresidue`). So the search cannot succeed before the least nonresidue (`no_witness_below`).
* **A failure would be special.** If p ≡ 1 mod 4 fails, then (p+1)/2 is a sum of two squares (`two_squares_of_not_test`).
* **Chains.** A prime p ≡ 1 mod 4 has a solution x | y | z exactly when p+1 has a divisor 3 mod 4 (`chain_iff`, `chain_iff_prime`). Every chain is a success of the test (`test_of_chain`). The prime 73 has no chain (`no_chain_73`) but passes. The chain criterion is in López, [arXiv:2206.10319](https://arxiv.org/abs/2206.10319).

## What the searches show

| Range | Method | Failures |
|---|---|---|
| odd primes below 100,000 | Lean theorem `below`, checked by the kernel | 0 |
| primes 1 mod 4 below 10⁹ (25,423,491 primes) | `cubic_search depth 1000000000` and `least 1000000000`, outside Lean | 0 |
| primes 1 mod 4 below 10¹⁴ | reported by Bello-Hernández, Benito and Fernández, not rerun here | 0 |

Some numbers from the same runs:

* The least a averages 1.17. Its record is 890, at p = 5,101,441, which has exactly one solution.
* The record for the least g below 10⁹ is 762,065, at p = 195,088,609.
* For primes 1 mod 4 below 2·10⁶ the number of solutions averages 0.152·ln²p (command `cubic_search count 2000000`). An independence heuristic, not proved here, gives 3/(2π²) ≈ 0.15198 for both this family and the classical one.
* Among primes in the six classes modulo 840, the last prime with one solution is 5,101,441 and the last with two is 2,922,529. Between 10⁸ and 4·10⁸ the minimum is four (command `cubic_search census 400000000`).
* For other numerators the same test is weaker. For 5/p it fails only at 541 and 1381 among primes below 10⁷, for 7/p at 30 primes, and for 6, 8, 9 and 10 at 131 to 1,038 primes (command `cubic_search numer 10000000`).

## Why the table of identities stops at 7

This section is about the nested family only. Elsholtz and Tao (Proposition 1.9 of [arXiv:1107.1010](https://arxiv.org/abs/1107.1010)) sort polynomial identities into seven families, and the three types below are the a = 1 cases of three of their four Type I families.

An identity of the nested family fixes two of h, k and a and lets the third run. It covers one class of n modulo its modulus. When that modulus is m times a part on which n ≡ 1, Lean reduces the identity to a small equation in m ([NestedCover](../ErdosStraus/NestedCover.lean)). There are three types.

* **Fix h and k** in the cubic. If hk = mD + 1 and n ≡ 1 mod D, then h+1 = uD, k+1 = vD and uvD = m + u + v (`cover_hk`).
* **Fix a and k** in the mutual form k ∣ n+a, 4a ∣ n+k. If k = mk′ and n ≡ 1 mod 4a and mod k′, then a+1 = wk′, mk′+1 = 4az and 4zwk′ = 4z + 1 + mk′ (`cover_ak_of_k`). If a = ma′ and n ≡ 1 mod 4a′ and mod k, then k+1 = 4a′w, ma′+1 = zk and 4zwa′ = z + 1 + ma′ (`cover_ak_of_a`).
* **Fix a and h** in the cubic, with h and k both 3 mod 4. If ha = mm′ + 1 and n ≡ 1 mod 4m′, then a+1 = wm′, hwm′ = h + 1 + mm′ and w ≡ 3m mod 4 (`cover_ah`).

For m = 11 these equations have twelve solutions: (h, k) = (3, 15), (15, 3); (a, k) = (3, 11), (14, 55), (1, 11), (12, 143), (44, 15), (11, 3), (22, 23); (a, h) = (4, 3), (3, 15), (1, 23). They put n in the class 7, 8 or 10 modulo 11 (`eleven_hk`, `eleven_ak_of_k`, `eleven_ak_of_a`, `eleven_ah`, together `eleven_cover`). So no identity of these types whose modulus is 11 times a part on which n ≡ 1 reaches the other two nonresidues, 2 and 6. The classes 7, 8 and 10 do pass when n ≡ 1 mod 4 (`test_of_mod_44`).

**Computed, not proved in Lean.** The same identities with modulus L^e times a part on which n ≡ 1 come from the solutions of XYZ − Y − Z = L^e, and `cover_search` lists them all. Take L = 11, 13, 17, 19, 23 and the nonresidue classes with no first-level identity (e = 1):

| L | classes | largest share covered |
|---|---|---|
| 11 | 2, 6 | 0.33 |
| 13 | 2, 5, 7 | 0.46 |
| 17 | 3, 5, 6, 7 | 0.55 |
| 19 | 2, 3, 10, 13 | 0.45 |
| 23 | 5, 7, 10, 14 | 0.31 |

Fix N. Among the numbers n ≡ 1 mod N in one of these classes, the identities whose remaining modulus divides N cover at most the share in the table. The bound comes from all levels with L^e ≤ 10¹¹ and a bound for the higher levels. So no finite list of identities of these three types covers such a class. The numbers it misses include a whole residue class prime to its modulus, so they include infinitely many primes by Dirichlet's theorem. In this family, for odd primes L < 200, every nonresidue class has a first-level identity only for L = 3, 5 and 7.

Others have reached the same three classes. Tao's blog post of 7 July 2011, "On the number of solutions to 4/p = 1/n_1 + 1/n_2 + 1/n_3", reaches exactly the classes 7, 8 and 10 mod 11 for p ≡ 1 mod 24 and says: "I do not know how to eliminate the 2,6 mod 11 classes." Swett's 1999 tables and Salez ([arXiv:1406.6307](https://arxiv.org/abs/1406.6307)) list the same three classes. Salez's table at modulus 24·55 leaves out, besides the squares, exactly the n ≡ 2 or 6 mod 11 with n ≡ 1 mod 5. We found no source that proves a nonresidue class cannot be covered by a finite list of identities. The only results of that kind we found are the classical ones for classes that contain a square. The result above rules out a finite table for the nested family. It says nothing about a proof by other means.

To reproduce:

```
cc -O2 -o cover_search cover_search.c
python3 cover_search.py check     # the list of identities against brute force
python3 cover_search.py level1    # first-level classes for odd primes L < 200
python3 cover_search.py measure   # the table above
```

**Outside the family.** The classes 2 and 6 mod 11 are reached once n ≡ 1 mod 13, by two Type II identities of Elsholtz and Tao (`solvable_of_mod_143`). If n ≡ 79 mod 143, write n = 143e − 64 with e ≥ 1 and b = 9e − 4. Then 4/n = 1/(4b) + 1/(36n) + 1/(9nb), because 9n + b + 4 = 144b. If n ≡ 105 mod 143, write n = 143e − 324 with e ≥ 3 and b = 4e − 9. Then 4/n = 1/(9b) + 1/(36n) + 1/(4nb), because 4n + b + 9 = 144b. So for the whole conjecture 11 is not an obstruction in this sense.

By computation only, not proved in Lean: with all seven families and n ≡ 1 on the rest of the modulus, every nonresidue class has a first-level identity for L = 3, 5, 7, 11 and 13. The first prime with missing classes is 17 (classes 5 and 7). For 23 the missing classes are 5 and 14, the same two that Tao's post reports. The completeness of these lists rests on hand reductions cross-checked by brute force. Whether a class such as 2 mod 11 can be covered completely by a finite list of identities from all seven families is not settled here.

Also computed only, not proved in Lean: take all seven families and n ≡ 1 modulo every prime up to 40 other than 11 and 13. Then the class 6 mod 11 is covered by explicit identities in every nonzero class mod 13, and the class 2 mod 11 in every nonzero class mod 13 except n ≡ 2 mod 13. For that pair a complete enumeration finds no identity whose modulus contains 11 and 13 at most to the first power. It is cross-checked by brute force but is not a formal proof. Identities with higher powers reached 130 of 300 sampled n (about 43%) when the product of the three fixed parameters was at most 2·10⁵, which understates the true share. Whether that pair can be covered completely is open. For 17, with n ≡ 5 or 7 mod 17 and n ≡ 1 modulo the other primes up to 40, 7 of 600 sampled n (about 1%) were reached with parameter products at most 3·10⁴, all by identities whose modulus contains 17³. One caution from these runs: the direct test with products at most 3·10⁴ reported the pairs 2 mod 11, 7 mod 13 and 6 mod 11, 4 mod 13 as uncovered, but identities with products 84,227 and about 10⁸ cover them. The programs are in [`identity_cover/`](identity_cover/README.md).

## What this does not show

A search to any bound proves nothing about larger primes. The test is one of the classical covering families, so it faces the same obstacle as every other test here. For a prime congruent to 1 modulo a large factorial, every small g fails (`delay`), and success has to come from the factorization of a specific number near p. Nothing we have forces that.

The number of pairs (b, c) with bc dividing p+b+c is odd for every prime p ≠ 3 (`odd_pairs`). This gives no shortcut: the refined parities we computed with the `parity` sub-command of `cubic_search` were not determined by a residue of p.

No cheap obstruction is expected either way. Bright and Loughran (Bull. London Math. Soc. 52 (2020), [arXiv:1908.02526](https://arxiv.org/abs/1908.02526)) show that there is no Brauer–Manin obstruction to solutions in natural numbers.

The useful point is narrower. If the conjecture "every prime 1 mod 4 passes this test" is true, it replaces a search over three parameters with a search over one.
