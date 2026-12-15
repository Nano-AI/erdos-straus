# How long can both searches fail?

[Paper](../output/pdf/joint-depth.pdf) · [Source](../article/joint-depth.tex) · [Arithmetic certificate](../Certificates/JointDepth.lean) · [Finite estimates](../Certificates/JointAnalytic.lean)

For a prime p congruent to 1 modulo 4, [two divisor tests](products.md) together capture all solutions. Start at s = 1 and increase s by one each time. Use positive integers throughout.

* A **product** hit needs D dividing s and w dividing 4sD + 1 such that p + w is divisible by 4s.
* A **split** hit needs e dividing s² such that p + 4e is divisible by 4s − 1.

Write i(p) and j(p) for the first hits of the two tests, allowing infinity. A hit of either kind with 2s < p gives a solution. A proof for every remaining prime would settle the conjecture. The [Lean equivalence](../ErdosStraus/Adjacent.lean) includes both directions.

## What a late first hit means

Consider p = 26,786,761. The first product hit is at s = 17. With D = 1, the number 4sD + 1 = 69 has divisor w = 3. And p + 3 = 26,786,764 = 68 × 393,923. So the first denominator x = (p + 3)/4 = 6,696,691 is as small as possible. A late hit in s can coexist with an immediate success in a search over x.

The first split hit is at s = 18. The divisor e = 12 of 18² works since 71 divides p + 48. The following examples have certificates of primality, exact first indices and actual solutions. All four primes are 1 modulo 840.

| p | i(p) | j(p) | Certified disjoint pairs |
| ---: | ---: | ---: | ---: |
| 26,786,761 | 17 | 18 | 1 |
| 23,385,443,761 | 53 | 48 | 1 |
| 26,467,755,544,441 | 17 | 18 | 4 |
| 583,802,442,649,441 | 53 | 48 | 4 |

Each pair consists of one solution with a single multiple of p and one with two multiples of p. In a family of four pairs all 24 denominators differ. The pair counts are lower bounds. [The tests](../test_joint.py) use full divisor lists for the first indices and exact rational arithmetic for the pairs.

## What holds without a size limit

Choose a prime r > 5 with remainder 5 modulo 12. Choose a nonempty finite set S of primes with remainder 23 modulo 24. Write 4t − 1 for the smallest one. If 3r < 4t − 1 < 5r, there are arbitrarily large primes p with all of the following properties.

* p is 1 modulo 840 and the first hits are exactly i(p) = r and j(p) = t.
* The least Type I product parameter d = sD is r.
* Every prime in S divides 3p + 2. Each odd-sized subset yields a [linked pair](paired.md). Together these give 2^(|S| − 1) pairs with no repeated denominator.

For instance, 71, 167 and 191 work together with r = 17. The three singleton subsets and the subset containing all three primes give the four pairs in the third row.

The argument fixes p modulo r and the primes in S. It keeps p a square at the remaining small moduli. A [quadratic character calculation](../ErdosStraus/JointLocal.lean) rules out earlier hits there. The only earlier split modulus that might contain r is 3r, and a separate divisibility argument rules that one out. Dirichlet's theorem then supplies infinitely many primes in the required progression.

[JointPrimes.lean](../ErdosStraus/JointPrimes.lean) proves this construction and a density result. For fixed admissible r and t, the set of primes in the progression 1 modulo 840 with those first indices has positive limiting density among all primes. Requiring any fixed number of disjoint pairs above both indices leaves that density unchanged. The thresholds in this statement are fixed before the prime bound goes to infinity.

## When the cutoff grows

Choose an integer cutoff B and put L = log B using natural logarithms. The paper bounds the proportion of primes that are 1 modulo 840 and miss both tests through B between

```
exp(−A L³)    and    exp(−a L³)
```

for some absolute constants A > a > 0, with changes of constants absorbing fixed factors. The bounds hold for sufficiently large X, B tending to infinity, log B ≤ κ (log X)^(1/4) for sufficiently small fixed κ, and primes in (X − h, X] with X^(1−δ) ≤ h ≤ X/2 for an absolute δ > 0. The constants differ. This determines the order of the negative logarithm of the proportion.

The lower bound still works if we prescribe which test wins, require both hits between B and (1 + ε)B for any fixed ε > 0, and require at least 2^(floor(L²) − 1) disjoint linked pairs. This is a quantitative obstruction to any fixed search limit. It leaves open the possibility of a prime with no solution anywhere.

## Where formal verification ends

* [JointLocal](../ErdosStraus/JointLocal.lean), [JointPairs](../ErdosStraus/JointPairs.lean) and [JointPrimes](../ErdosStraus/JointPrimes.lean) give the arithmetic and fixed-index results in Lean.
* [JointSieve](../ErdosStraus/JointSieve.lean) checks a finite sieve with specified numerical bounds. At each stage some earlier congruences may already be known to hold. A union bound gives the cost of avoiding the corresponding exclusions at the new coordinate. [JointProcess](../ErdosStraus/JointProcess.lean) and [JointSurvival](../ErdosStraus/JointSurvival.lean) turn bounds on the first and fourth moments of these costs into a lower bound on the surviving fraction, including either requested character sign. [JointCylinder](../ErdosStraus/JointCylinder.lean) bounds individual restrictions and [JointLCM](../ErdosStraus/JointLCM.lean) bounds overlaps of arbitrary order.
* [JointFourier](../ErdosStraus/JointFourier.lean), [JointTransfer](../ErdosStraus/JointTransfer.lean) and [JointGallagher](../ErdosStraus/JointGallagher.lean) check the finite transfer from a bound on character sums to a bound on weighted counts. The proof accounts for a possible exceptional real character.
* The estimates of the arithmetic sums, the construction of the approximating functions of bounded conductor, the prime estimate and the growing-cutoff conclusions are **paper arguments**. The main external inputs are [Murakami, Appendix A and §8](https://hexagonmath.org/pdf/2612.01937), [Elsholtz and Tao, Proposition 1.4](https://arxiv.org/pdf/1107.1010v6) and [Montgomery and Vaughan, Lemma 4.3](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf#page=3). The argument allows a possible exceptional zero throughout.

See the [rebuild instructions](../article/README.md) for the two certificate files and the PDF. Run `python3 -B -m unittest -v test_joint` for the independent arithmetic checks.
