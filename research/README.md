# What can force a solution?

The goal is to show that **each** remaining prime p has a triple. This goal is still open.

* [Moving the prime](flips.md) explores all six ways to place it on three positive factors. At 738,499,129 both types occur but every target is isolated. Lean checks the example and two sharp bounds.
* [Sharing a product](transfers.md) gives two exact tests for a pair of solutions of opposite types. At p = 2,521 both types exist but never at a common product. Lean checks the exclusion and a general count of the cases in which different factorizations can work. [Every pattern](transfers.md#which-outcomes-can-we-prescribe) occurs on one constructed list, including simultaneous failure of all its tests at primes with many solutions elsewhere.
* [All powers at once](towers.md) gives a fixed number of triples at **every positive exponent** for almost all prime bases and all numerators in any fixed range. Their denominators remain different after stripping every factor of p.
* [Powers of a fixed base](powers.md) gives a construction for every multiple of a sufficiently high power of any fixed base. The Lean theorem also separates solutions at different powers after removing all prime factors of the base.
* [One denominator](coordinates.md) asks how far a polynomial formula can take us. For a specific prime, Lean excludes every degree when just the three lowest coefficients and the common denominator have size at most 11.
* [One divisor test](nested.md) asks only for g such that the least positive residue of −p modulo 4g divides 4g+1. The family and the conjecture that every prime 1 modulo 4 passes are due to Bello-Hernández, Benito and Fernández ([arXiv:1010.2035](https://arxiv.org/abs/1010.2035)). Lean proves which solutions this finds and checks every odd prime below 100,000. Our search outside Lean finds no failure below 10⁹, and their check reaches 10¹⁴. The classical sibling test fails at fourteen primes below 10⁹.
* [Which common divisors occur](../ErdosStraus/GcdDensity.lean) is settled for almost all primes p ≡ 1 modulo 4. Every g in a fixed finite list is the gcd of a solution with two multiples of p. It is the gcd of a solution with one multiple of p exactly when g is a nonsquare modulo p. The nonsquare condition follows from Yamamoto's 1965 reciprocity condition (Lemma 4), and [Kastoris](https://doi.org/10.5281/zenodo.24695011) states it for p ≡ 1 modulo 8 and proves a stronger, uniform converse there. New here are only the Lean proof, the case p ≡ 5 modulo 8 and the statement for two multiples of p.
* [Exchanging two denominators](exchanges.md) gives a prime where every route from the three standard triples for 1/p misses every target. Lean checks that all 65 reachable vertices have been accounted for.

[The elementary square-root theorem](pointwise.md) is a Lean-checked upper bound on the number of sorted solutions, even summed across all numerators. The [scaling equivalence](../ErdosStraus/PointwiseExistence.lean) turns existence into a question about common divisors of triples for 1/p.

[Two tests at consecutive moduli](products.md) give a Lean equivalence for the whole problem. Every increasing Type I solution for a prime p ≡ 1 modulo 4 has a unique product parameter. Combining the resulting test with the Type II construction gives a single search index s. For any T with 4T−1 prime and greater than 7 we can force the first success to occur at T. This delay theorem is unconditional and concerns these two tests only.

[Joint delays](joint-depth.md) gives examples and the proof of prescribing both first hits. The accompanying [paper](../output/pdf/joint-depth.pdf) estimates the proportion of primes that miss both tests through a growing cutoff. The fixed-index theorem, the finite survival argument and the finite Fourier calculation have Lean proofs.

[What can a count tell us about one prime?](prime-counts.md) covers typical primes, the Type I mean, short windows, composite inputs, distinct numerators and limits of the sieve. It links the finite proofs and identifies the analytic steps that remain outside Lean.

[Divisor cycles](orbits.md) give an exact rule for a specified first denominator when a repeated factor covers a sufficiently short cycle. This strengthens the earlier counting method at p = 1,201. The [cycle note](../output/pdf/divisor-cycles.pdf) includes the classification at shifts 31 and 223, a general prime-factor test, and the example showing where the power-of-two requirement matters.

[The Lean density proof](../ErdosStraus/PrimePairs.lean) uses the prime number theorem in fixed progressions and a finite variance calculation. It proves that possible prime exceptions have relative density zero. It also gives [exact limits for fixed B and K](../ErdosStraus/ExactDensity.lean). The separate quantitative bounds in [abundance.md](abundance.md) use additional estimates.

**Two results connect the three approaches.** [Pairing the two types](paired.md) gives an exact prime factor test for two choices of parameters and a Lean proof that any prescribed number of early misses can coexist with arbitrarily many pairs of solutions using completely different denominators. [Counting disjoint solutions](abundance.md) uses a sieve to show that almost all primes have many such Type II solutions. The latter argument uses external estimates. Its last section treats primes with unusually long initial failures under Dirichlet GRH.

* [Contradiction](contradiction.md) gives a common necessary condition for all four searches. In round one it also suffices. At `p = 47881`, round 43 passes every sign test and fails all four exact tests. The prime succeeds elsewhere.
* [Counting](counting.md) gives a lower bound using the prime factors of a chosen first denominator. It can guarantee several distinct triples, but gives zero at every shift for `p = 1201`. There are 11 actual triples.
* [Construction](construction.md) fixes a denominator `p t` and tries two remainders. It works on all 30 late examples in the saved scan. For every fixed limit there are primes that defeat it.

These are statements about the methods. No counterexample to Erdős–Straus follows. In particular, t is a scaled denominator, while j indexes rounds of the earlier four searches.

[The five-window search](windows.md) gives a Lean-verified cutoff for both types of solution. [Simultaneous misses](simultaneous.md) shows that under a special case of Dickson’s conjecture, even the union of all seven searches can miss for any prescribed number of rounds on primes that have solutions.

## Many solutions can all escape the first B construction attempts

**Theorem verified in Lean.** Choose any positive B and K. There are arbitrarily large primes p congruent to 1 modulo 840 with all three properties below.

1. Every positive integer through B is a square modulo p.
2. The construction fails at every `t = 1, …, B`.
3. There are at least K distinct solutions `x < y < z`, with different middle denominators `y = p t` and `t > B`.

[Delayed.lean](../ErdosStraus/Delayed.lean) proves this in `many_after_misses`. Its first property is stated as Jacobi symbol +1, equivalent to being a nonzero square for prime p. The theorem explains why even a large solution count gives no fixed bound on how early the t construction must work. It leaves the four-route round bound undecided.

**Proof.** Put `L = (4B+840)!`, `R = 4L−1` and `Q = R^(2K)`. Choose a prime p larger than Q satisfying

```
p ≡  1 mod L
p ≡ −1 mod Q.
```

The moduli are coprime. The Chinese remainder theorem gives a single class coprime to their product, and [Dirichlet's theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf#page=1) gives arbitrarily large primes in it. Lean uses Mathlib's proof of this theorem.

For each positive j through B, both 4j and 4j−1 divide L. Reciprocity gives `(j|p) = +1` since `p ≡ 1 mod 4j`. Also `p ≡ 1 mod 4j−1` precludes the t construction at t = j. Both of its candidate remainders equal `3j−1 > j`.

Now take the K odd powers `q = R, R³, …, R^(2K−1)`. Each divides p+1, is smaller than p, and is 3 modulo 4. Set

```
t = (q+1)/4      b = (p+1)/q
x = bt           y = pt          z = ptb.
```

Since `4tb = p+1+b`, the triple works. Since `1 < b < p`, it is strictly ordered. Distinct q give distinct middle denominators. These are the symmetric choices `d = m = t` of the construction.

**Small illustration.** For p = 78,121 both t = 1 and t = 2 fail. The factors 11, 67, 583 and 3,551 of p+1 give four solutions at t = 3, 17, 146 and 888. At t = 3 the triple is `(21306, 234363, 1664446026)`. This example uses smaller moduli than the general proof.

## How the searches fit together

For a fixed t, put `q = 4t−1`. We seek `dm = t²` with `q | p+4d`. Two connections are worth distinguishing.

**Which classes are covered?** Write t/m in lowest terms as A/C. Then `t = ACD`, `d = A²D`, `m = C²D` for a positive integer D. Since `4ACD ≡ 1 mod q`, the condition is exactly `q | pC+A`. This is the classical Type II family used by [Trybushnyi, Lemma 2.1](https://arxiv.org/pdf/2611.14167v2#page=6), specialized to numerator 4. Conversely any such parameters give a split, even without requiring coprimality before reducing the ratio. [SplitClasses.lean](../ErdosStraus/SplitClasses.lean) proves the equivalence with reduced parameters and the necessary sign `(q|p) = −1` for p prime congruent to 1 modulo 4.

**How many distinct triples?** At most two divisors d work for each t. The congruence fixes d modulo q and also fixes its complementary divisor m modulo q. On the side d ≤ t this determines d uniquely, and on the side d > t it determines m uniquely. The two-divisor bound is sharp at p = 1201 and t = 8, with d = 2 and 64. Across t values we must still sort denominators before counting. The choices `(t,d) = (8,64)` and `(39,1521)` give the same sorted triple `(312,9608,46839)`.

### A shorter cutoff for triples with two multiples of p

Suppose p is prime, p ≡ 1 modulo 4, and `x < pt < pZ` is a solution. Set `x = floor(p/4)+j` and `a = 4j−1`. The equation gives `x < at < 2x`. In fact `d = at−x` divides t² and satisfies `p+4d = a(4t−1)`. This is the very same triple viewed via the construction. From `2at < 4x = p+a`,

```
(4j−1)(2t−1) < p.
```

So if `(4K+3)(2K+1) ≥ p`, the two indices cannot both exceed K. Trying the first K choices for x and for t covers this entire type, in about `√(p/8)` rounds. [TypeIIWindow.lean](../ErdosStraus/TypeIIWindow.lean) verifies the inequality and cutoff. This counts rounds, with a divisor search still needed at each x. The [product searches](windows.md) cover triples with only one multiple of p using a larger cutoff.

## Evidence and limits

The new Lean results cover the shared necessary condition, the absence of a fixed supply of small prime witnesses, the construction and its obstructions, the parameter equivalence, the multiplicity bound, the delayed solutions and the two-index cutoff. The converse in round one, the counting lower bound and the logarithmic subsequence in the construction note are paper arguments. The interval counts and the individual search experiments are computations.

For context, [Trybushnyi's preprint, Theorem 1.1](https://arxiv.org/abs/2611.14167) bounds how many integers up to N could be exceptions. At numerator 4 it gives a proportion tending to zero. The upper bound on the number itself grows without bound, so it permits individual exceptions. See [version 2](https://arxiv.org/pdf/2611.14167v2) for the precise statements. We use its elementary formula and intermediate sieve estimates. We have not independently rebuilt the paper's formalization.

Run from the project root with assertions enabled.

```sh
lake build
lake env lean Certificates/PairedPrime.lean
python3 -B -m research.paired
python3 -B -m research.contradiction
python3 -B -m research.counting
python3 -B -m research.construction
python3 -B -m unittest -v test_research test_depth test_windows
```

[The cross-checks](../test_research.py) independently enumerate the Type II classes for t through 60, compare all sorted solutions with two multiples of p for eligible primes below 1,000 against the cutoff, and check the examples above.
