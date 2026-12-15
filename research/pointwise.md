# A square-root bound for three unit fractions

[Elementary proof (PDF)](../output/pdf/differences.pdf) · [Source](../article/differences.tex) · [Lean checks](../Certificates/Pointwise.lean) · [Search](../pointwise.py)

Let F(m,n) count the positive integer triples x ≤ y ≤ z satisfying

```
m/n = 1/x + 1/y + 1/z.
```

We count each sorted triple once. Repeated denominators are allowed. Both m and n can be arbitrary positive integers. For every real ε > 0 the following bounds hold, with constants depending only on ε.

* F(m,n) ≤ C(ε) n^ε √(n/m).
* The sum of F(m,n) over all positive m is at most C(ε) n^(1/2+ε).

[PointwisePower.lean](../ErdosStraus/PointwisePower.lean) and [PointwiseScale.lean](../ErdosStraus/PointwiseScale.lean) state the results with integer powers. For every integer k ≥ 1 there is a constant C depending only on k for which

```
(m F(m,n)²)^k ≤ C n^(k+1)
(sum over m of F(m,n))^(2k) ≤ C n^(k+1).
```

Take a 2k-th root and choose 1/(2k) ≤ ε. The same files prove finiteness, so a set of infinite size cannot be counted as zero by the natural-number cardinality convention.

## Which part concerns existence?

[PointwiseExistence.lean](../ErdosStraus/PointwiseExistence.lean) identifies F(4,p) with the number of marks of the [two interval searches](interval.md) at a prime p congruent to 1 modulo 4, up to any index N with 2N ≥ p. It also gives a second interpretation for every n. F(4,n) counts exactly the solutions for 1/n whose three denominators are divisible by 4.

For example, 1/5 = 1/8 + 1/16 + 1/80. Divide all three denominators by 4 to get 4/5 = 1/2 + 1/4 + 1/20. The common divisor can be larger than 4. The triple (6,60,60) also represents 1/5, but its common divisor 6 does not permit this division.

The conjecture requires **one qualifying triple for every remaining prime**. Even the upper bound summed over all numerators permits F(4,p) = 0. A proof that many numerators occur would still need to control which ones occur.

## Why comparing solutions helps

Fix a reduced input m/n. For each denominator xᵢ write nᵢ = gcd(n,xᵢ) and Pᵢ = n/nᵢ. Each Pᵢ is a divisor of n. Fix this pattern. Removing the three gcds leaves three products, and the original equation becomes

```
x₁ = n₁ a c d,   x₂ = n₂ b c d,   x₃ = n₃ a b d
m a b c d = P₁ b + P₂ a + P₃ c.
```

Set u = gcd(P₂,P₃) and q = gcd(P₁,P₂). In the rest of this section y and z are **indices**, separate from the denominators. They are the positive integers defined by

```
m a c d = P₁ + u z,      m a b d = P₃ + q y.
```

Choose a positive integer R with mR² ≥ 32n. If one of y,z is at most mR, its residue class modulo m leaves at most R+1 choices. If one of ac, bc, cd is at most R, choose that product. Factorizations then recover each tuple with only a divisor-function loss.

For the remaining tuples the proof gives a ≤ R, z < maq and 8yz ≤ (ma)²R. Group tuples by a and by the interval 2^e ≤ y < 2^(e+1). Pick one reference tuple in each nonempty group and compare any tuple with it. Write primes for reference values. Both differences

```
j = (z − z′)/(ma),      l = (y − y′)/(ma)
```

are integers. They satisfy

```
(1 + |j|)(1 + |l|) ≤ R,      a divides u P₃ j + q P₁ l.
```

To see the divisibility, multiply out the last expression. It equals d(P₁ b + P₃ c) − d′(P₁ b′ + P₃ c′). Both terms are divisible by a by the original equation.

If the expression is zero, coprimality forces q to divide j. Since |j| < q, both differences vanish, and the reference and target triples coincide. This is the step that needs the size exclusion. Before it, the triples (50,182,325) and (75,84,300) for 1/35 give a zero expression despite being different.

Otherwise the small product and the signs specify the differences up to a divisor choice. Their nonzero linear combination specifies a up to another divisor choice. This recovers the group, the reference pair, and then the target. Crucially the difference pairs are counted **across all values of a**. Paying separately for each a would lose the improvement.

## Exact finite statement

Write τ(t) for the number of divisors of t and E for the largest τ(t) with 1 ≤ t ≤ 36n⁵. For reduced m/n, [count_le](../ErdosStraus/PointwiseCount.lean) gives

```
F(m,n) ≤ 28 (R+1) τ(n)³ E³
```

whenever any one of 32n ≤ mR², 12n² ≤ m³R³ or 36n³ ≤ m⁴R⁵ holds. The last two options need only the short cases. The first option includes the comparison argument. [DivisorEnvelope.lean](../ErdosStraus/DivisorEnvelope.lean) proves τ(t)^k ≤ (k^k)^(2^k) t for every positive integer k.

| Step | Lean source |
| --- | --- |
| Every solution has a relative gcd pattern | [PointwiseNormalize](../ErdosStraus/PointwiseNormalize.lean) |
| Integral indices and cutoffs | [PointwiseIndices](../ErdosStraus/PointwiseIndices.lean), [PointwiseBound](../ErdosStraus/PointwiseBound.lean) |
| Unique recovery and size bounds | [PointwisePattern](../ErdosStraus/PointwisePattern.lean), [PointwiseHeight](../ErdosStraus/PointwiseHeight.lean), [PointwiseLarge](../ErdosStraus/PointwiseLarge.lean) |
| Divisibility, zero case and product bound | [PointwiseDifference](../ErdosStraus/PointwiseDifference.lean), [PointwiseArea](../ErdosStraus/PointwiseArea.lean) |
| Divisor ranks and comparison to a reference | [PointwiseShort](../ErdosStraus/PointwiseShort.lean), [PointwiseReference](../ErdosStraus/PointwiseReference.lean) |
| Count, finiteness and integer powers | [PointwiseCount](../ErdosStraus/PointwiseCount.lean), [PointwisePower](../ErdosStraus/PointwisePower.lean) |
| All numerators and the remaining existence problem | [PointwiseScale](../ErdosStraus/PointwiseScale.lean), [PointwiseExistence](../ErdosStraus/PointwiseExistence.lean) |

## How listing solutions can reveal prime factors

[Deterministic listing paper](../output/pdf/listing.pdf) · [Lean checks](../Certificates/Listing.lean) · [Tests](../test_listing.py)

Suppose m k = n + 1. The smallest possible first denominator is k. Subtracting 1/k leaves exactly 1/(nk), so

```
(y − nk)(z − nk) = (nk)².
```

Every positive divisor d of (nk)² up to nk gives exactly one sorted pair. Its first entry is y = nk + d. In particular, every divisor of n occurs among the offsets y − nk.

For an odd integer N > 1, take n = N or 3N, whichever is 3 modulo 4. Use m = 4. Scan the first row of a lexicographically sorted list. The first offset greater than one that divides N is its smallest prime factor. For N = 35 we get n = 35, k = 9 and nk = 315. The offset 3 occurs but fails the divisibility test. The offset 5 gives the factor 5. [Lean proves the recovery rule](../ErdosStraus/PointwiseFactor.lean) for every such N.

The first row has at most the number of divisors of (nk)², which grows more slowly than any fixed positive power of n. A deterministic algorithm with that same bound on time to the first output and between sorted outputs for 4/n would therefore give a deterministic subpower factoring algorithm.

The paper estimates **total** listing time separately. With the factors of n supplied, it gives a deterministic bound of order n^ε √(n/m) bit operations for every fixed ε > 0. Otherwise the cost of factoring n once can be added. The paper's n^(1/5+ε) factoring bound is absorbed by the listing bound for fixed m, including 4. The complexity estimates and the conditional appendix are paper arguments. The Python code materializes and sorts the results.

## Reproduce

```sh
lake build
lake env lean Certificates/Pointwise.lean
python3 -B -m unittest -v test_pointwise
python3 -B pointwise.py 4 1201 --count
python3 -B pointwise.py --all-numerators 35 --count
python3 -B pointwise.py --terms 4 3 2
```

The two count commands return 11 and 1,209. Omit `--count` for the actual lists. In the last command the first 4 is the requested number of terms and the target fraction is 3/2. The search uses integer arithmetic. An optional SymPy backend for factorization is available with `uv run pointwise.py 4 1201`. Trial division can be slow on large numbers. The expected bit-time proof in the paper assumes a theoretical subpower factoring algorithm. The implementation has no such timing guarantee.

The [tests](../test_pointwise.py) compare full lists with a direct search that fixes the smallest denominators. They also check the signed floor sums, the zero example and the paper's nine-candidate congruence rectangle for p = 262,627,071,137. The latter is one rectangle only.

## Literature and scope

[Elsholtz and Tao, Proposition 1.7](https://arxiv.org/pdf/1107.1010v6#page=6) give the earlier 3/5 exponent for Type I solutions at primes. [Elsholtz and Planitzer, Theorem 1](https://arxiv.org/pdf/1805.02945#page=2) treat general fractions using the gcd patterns above. [Hu, Theorem 1.1 and equation (1.3)](https://hexagonmath.org/pdf/2612.02171#page=2) reports a stronger subpower upper bound using a recent geometric preprint. The Lean proof uses Hu's elementary scaling observation. It is independent of that geometric claim, which we have not verified. We make no claim of priority.

The [earlier analytic approach](../output/pdf/pointwise.pdf) ([LaTeX](../article/pointwise.tex)) uses correlations of modular inverses. Its three-term exponent 7/12 is weaker than the elementary 1/2. The analytic method, the expected enumeration time and the extensions to four or more terms are paper arguments. The Lean files verify the three-term count.
