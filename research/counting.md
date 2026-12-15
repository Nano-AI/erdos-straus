# Counting solutions at a single prime

We can sometimes force several solutions from the prime factors of a single first denominator. At `p = 337201` the bound below proves at least eight triples with `x = 84303`. Exact counting gives twenty. At `p = 1201` the bound is zero across the whole search even though the equation has solutions. This is a pointwise sufficient condition with a concrete failure case. The proof here is on paper and the checks use Python.

## A collision does not force the right residue

Fix a prime `p ≡ 1 mod 4` and a shift `a ≡ 3 mod 4` with `3 ≤ a < p`. Write `x = (p+a)/4` and `b = px`. A slice means all triples with this x and `x < y < z`.

The exact count for this slice is

```
C(p,a) = ½ × number of divisors d of b² with d ≡ −b mod a.
```

Indeed `(ay−b)(az−b) = b²`. Both factors are positive by the equation. The shift a is coprime to b since a is odd, `4x = p+a` and `a < p`. If d has the required residue then so does its partner `b²/d`. The resulting denominators both exceed `b/a > x`. The only possible fixed point is d = b, which would require a to divide 2. Each pair therefore gives one sorted solution.

Write `b = ∏ r^e` with one term per distinct prime r. A divisor of b² is specified by choosing an exponent `e+t_r` with `−e ≤ t_r ≤ e`. Dividing the congruence by b yields the exact test

```
∏ r^(t_r) ≡ −1 mod a.
```

Each exponent vector and its negative give the same sorted triple. Different pairs of vectors give different triples by prime factorization. Across shifts the first denominators differ, so any sum of slice lower bounds gives a lower bound for the prime.

At `p = 1201, a = 11` we have `b = 1201 × 3 × 101`. There are 27 exponent vectors and only 10 invertible residues. Both 1201 and 101 reduce to 2, and 3 reduces to `2^(−2)`. All products are powers of 2 with exponents from −4 to 4. Since 2 has order 10 and −1 equals `2^5`, **the only missing residue is exactly the one we need**. A high average count across residues cannot establish a positive count at −1. Averaging across primes has a separate limitation, as an average permits individual zeros.

## A usable lower bound for prime shifts

Suppose `a = 2h+1` with both a and h odd primes, and no prime factor of b is −1 modulo a. Split factors of b into squares and nonsquares modulo a.

* Let R count the square factors other than residue 1, with multiplicity.
* Let N count all nonsquare factors with multiplicity, and let s count the distinct nonsquare primes.
* Set `D = ∏ (2e+1)` over prime factors equal to 1 modulo a.

Then

```
C(p,a) ≥ D × sum of binomial(s,f) over odd f with 1 ≤ f ≤ min(s, 2R+N−h+1).
```

In particular `N > 0` and `2R+N ≥ h` guarantee a solution. The proof follows from the general bound below. At `p = 337201, a = 11` we have `b = 337201 × 3² × 17 × 19 × 29`. Only 3 is a square modulo 11 among those primes, so `R=2, N=s=4, h=5, D=1`. Both f = 1 and f = 3 qualify, giving `4 + 4 = 8` guaranteed triples.

## Proof, including composite shifts

Choose a prime `q ≡ 3 mod 4` dividing a. Such a prime exists because the product a has remainder 3 modulo 4. Give each unit modulo a a sign using its reduction modulo q, positive for squares and negative for nonsquares. The squares form a subgroup of index two modulo q since each nonzero square has two roots. The sign is multiplicative and −1 has negative sign since an element of order four cannot occur modulo q. Write G for the group of positive units modulo a, with `h = φ(a)/2`. Multiplication by −1 pairs the two signs.

**Growth lemma.** Choose elements g of G with respective widths k. Each contributes `1, g, …, g^k` to a product. All of G is attained if every proper positive divisor d of h satisfies

```
sum of k over steps with g^d ≠ 1 mod a   ≥   h/d − 1.
```

To see this, replace each step by k successive choices between 1 and g. Let S be the final product set and H its stabilizer, the subgroup of elements u with `uS = S`. Suppose H has size `d < h`. In the quotient G/H the final set has trivial stabilizer because S consists of whole H-cosets. Each step with `g^d ≠ 1` lies outside H. Each such step must increase the current number of cosets by at least one. Otherwise the current set is unchanged by g, and multiplying by all subsequent choices preserves that symmetry, a contradiction. Starting with one coset gives all `h/d` of them by the inequality, which forces S = G. The alternative H = G already gives S = G. This is a direct argument for these products. For the general stabilizer method see [DeVos on Kneser's theorem](https://arxiv.org/abs/1303.3539).

**Separate factors congruent to 1 or −1 modulo a.** Let B₊ and B₋ be the numbers of exponent vectors on just these factors with products 1 and −1 respectively. The following formulas count their multiplicities.

```
D = ∏ (2e+1) over r ≡ 1
M = ∏ (2e+1) over r ≡ −1
E = sum of e over r ≡ −1
B₊ = D × (M + (−1)^E)/2
B₋ = D × (M − (−1)^E)/2
```

The signed sum of `(−1)^t` from −e through e is `(−1)^e`. Multiplying these sums gives the difference of the two counts. Taking every remaining exponent zero already gives `B₋/2` triples.

**Use parity for the remaining factors.** Choose a nonempty subset J of the remaining negative-sign primes. Require precisely those negative-sign primes in J to have odd signed exponents. The rest of the negative-sign primes have even signed exponents. Positive-sign primes are unrestricted.

* Each remaining positive-sign prime contributes `g = r, k = 2e`.
* Each remaining negative-sign prime contributes `g = r²`. Its width k equals e when the chosen parity agrees with e, and e−1 otherwise.

These choices form a translate of the product set in the lemma. All have sign `(−1)^|J|`. When the growth test passes, every residue with that sign occurs, including the residue `(−1)^|J|` itself. At least two distinct vectors realize that residue since reversal preserves it and J forces a nonzero exponent. Pair these vectors with the required signs of the separated factors, then divide by two for reversal. Each qualifying J adds **B₊ if its size is odd, B₋ if even**. Different J give disjoint vectors even after reversal. This proves the general lower bound used in the code.

For the prime-shift formula above, G has prime order h, so only d = 1 needs testing. All remaining steps are nonidentity. Also `b ≡ 4x² mod a`, so N is even. With no −1 factors, only odd J contribute. Each odd J flips the parity away from e for an odd number f of distinct negative-sign primes. Conversely each odd set of f flips gives one odd J. The total width is `2R+N−f`. Requiring it to reach h−1 gives the stated binomial sum.

## Why the bound falls short

At p = 1201 all 300 allowed shifts give lower bound zero. Exact counting finds 11 triples across seven shifts. At a = 23, for example, `b = 1201 × 2 × 3² × 17` gives `2R+N = 8`, below h = 11. Yet the target occurs, producing three triples including `(306, 15980, 172727820)`. Forcing an entire sign class to appear asks for more than hitting the target residue.

There is a structural limit. Apart from the direct contribution from −1 factors, a successful growth test with `h > 1` needs `h−1 ≤ 2Ω(b)` by d = 1, where Ω counts prime factors with multiplicity. Since `x < p/2`, we have `Ω(b) = 1+Ω(x) < log₂ p`. The growth argument can therefore only help when `φ(a) < 4 log₂ p + 2`. For a prime shift this confines a to a logarithmic window. A proof covering every p would need a way to force an appropriate factorization at some shift or to guarantee a single target without covering the whole sign class.

## Reproduction

From the project root run `python3 -B -m research.counting`. The script compares the exponent count and the bound against direct divisor enumeration in `search.py`. Across the 80 primes congruent to 1 modulo 4 below 1,000 it checks all 9,137 slices, finding 1,005 guaranteed triples against 2,078 observed. It also checks the examples and all shifts at p = 1201. These checks test the implementation over a finite range.
