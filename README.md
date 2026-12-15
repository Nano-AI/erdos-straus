# Exploring the Erdős–Straus conjecture

**Status.** This repository is an AI-assisted exploration, written with OpenAI Codex and Anthropic Claude under human direction. It does not prove the conjecture.

* **Machine-checked:** the Lean code in `ErdosStraus/`. It builds with `lake build`, contains no `sorry` and declares no axioms of its own.
* **Not reviewed by a mathematician:** the PDFs in `output/pdf/`, their LaTeX in `article/` and the notes in `research/`. Any argument there that is not backed by a linked Lean theorem is a working draft and may contain errors.
* **Novelty is not established.** Some results here may already be in the literature.

Licensed under [Apache 2.0](LICENSE).

For each integer `n ≥ 2`, can we find **three** positive integers `x, y, z` satisfying the following equation?

```
4/n = 1/x + 1/y + 1/z
```

We use the [Elsholtz–Tao formulation](https://arxiv.org/abs/1107.1010), which allows repeats. For example, `4/2 = 1/1 + 1/2 + 1/2`. The [historical paper](https://users.renyi.hu/~p_erdos/1950-02.pdf#page=4) asks for **at most three distinct** unit fractions when `n > 4` on printed page 195 (PDF page 4). Check the convention before comparing results.

## What remains to prove

[Research note (PDF)](output/pdf/divisor-cycles.pdf) · [Worked examples](research/products.md) · [Lean equivalence](ErdosStraus/Adjacent.lean) · [Checks](article/README.md)

**The conjecture remains open in this project.** For each prime p in the six remaining residue classes modulo 840, it suffices to find one integer s with 0 < 2s < p where either of two divisor tests works. One uses 4s−1 and the other uses 4s. Lean proves both directions, including the reduction from all integers to these primes.

[How long can both searches fail?](research/joint-depth.md) Lean proves that we can prescribe **both first indices** for a family of index pairs, in either order, while forcing many solutions with no shared denominator. The [paper](output/pdf/joint-depth.pdf) also estimates the proportion of primes missing both tests as the cutoff grows. The quantitative claim uses analytic estimates outside Lean.

We can also prescribe a long delay. For every T with 4T−1 prime and greater than 7, infinitely many primes p ≡ 1 modulo 840 first pass either test at exactly T. These primes have solutions. This rules out a fixed cutoff for these two tests. The missing step is to force a hit somewhere in the allowed range for *every* remaining prime.

[Either test can be the first to succeed](research/products.md#when-the-product-succeeds-first), at arbitrarily large steps. In fact, [every finite pattern](ErdosStraus/AdjacentDensity.lean) of the two tests through B seen at a prime p > 4B congruent to 1 modulo 840 recurs on a positive proportion of primes. This remains true with any fixed number of later disjoint pairs of solutions.

For a prime p ≡ 1 modulo 4, consider the increasing solutions where exactly one denominator is divisible by p. A [separate Lean proof](ErdosStraus/ProductTriple.lean) gives each such solution a unique positive integer d. It also recovers the solution uniquely from an admissible d. This makes it possible to count such solutions without double counting different choices of the first denominator.

## Can we convert one solution into another by moving p?

[Explanation and exact examples](research/flips.md) · [Article](output/pdf/flips.pdf) · [Lean checks](Certificates/Flips.lean)

At **p = 738,499,129** both types occur. Yet holding the three normalized factors fixed and moving the prime fails at every solution, even if we ask only for an integral quotient. Lean rules out all five alternatives for arbitrary positive factors. Two sharp bounds make the finite certificate possible. The [analytic companion](output/pdf/isolated.pdf) studies primes with few exceptions to this obstruction.

## Can the two types use the same product?

[Worked examples and proofs](research/transfers.md) · [Exact criteria](output/pdf/transfers.pdf) · [Counting](output/pdf/mixed.pdf) · [Prime families](output/pdf/sparse.pdf) · [Lean checks](Certificates/Transfers.lean)

For a prime p ≡ 1 modulo 4, a solution has one or two denominators divisible by p. Each type has a test indexed by a product of two coprime factors. Lean verifies that p = 2,521 has both types, yet no product works for both. At p = 391,441 one product works for both only by using different factorizations. Lean also bounds the number of such parameter choices through T by a constant times T^(2/3+ε) for any ε > 0. The sieve paper gives infinite families on both sides of this distinction. The analytic proof is outside Lean.

[We can prescribe all four outcomes](research/transfers.md#which-outcomes-can-we-prescribe) at each of K products chosen in advance by the construction. Every one of the 4^K patterns occurs at infinitely many primes, even within p ≡ 1 modulo 840. [Lean verifies](ErdosStraus/MixedDensity.lean) that for each fixed J, even the class where every chosen product fails has at least J other solutions at almost every prime in it. This demonstrates how much an individual test can miss.

## Constructions and two ways a search can fail

[One prime, all positive exponents](research/towers.md) · [Paper](output/pdf/towers.pdf) · [Lean theorem](ErdosStraus/TowerDensity.lean) · [Example](ErdosStraus/TowerExample.lean)

Fix any positive integers M and K. For a proportion of primes p tending to one, there are K triples for **every** m/pⁿ with 1 ≤ m ≤ M and n ≥ 1. All denominators across this infinite collection remain distinct even after removing every factor of p. Lean verifies this statement, including arbitrarily large examples in any fixed reduced residue class. The exceptional set could still contain infinitely many primes.

[Powers of a fixed base](research/powers.md) give a positive result. Fix any B ≥ 2 and m ≥ 1. For every sufficiently large n, every positive multiple N of Bⁿ has more than any prescribed fixed power of n in strictly increasing representations of m/N, with all denominators different. The threshold depends on the base, numerator and chosen power. This leaves the first exponent for a general prime unresolved.

[Polynomial formulas](research/coordinates.md) face a concrete limit at p = 139,819,681. Lean proves that no denominator of any solution is the value of an integer polynomial in p divided by E, when 1 ≤ E ≤ 11 and the first three coefficients have absolute value at most 11. Higher coefficients are unrestricted.

[Exchanging two denominators](research/exchanges.md) can also fail forever. At p = 29,743,561 there is a solution, but keeping one entry at each move from the three scaled representations of 1 reaches only 65 triples for 1/p. None has all entries divisible by four. Lean verifies the entire component.

## An elementary square-root bound in Lean

[Paper](output/pdf/differences.pdf) · [Plain-language guide](research/pointwise.md) · [Lean theorems](Certificates/Pointwise.lean) · [Exact search](pointwise.py)

Let F(m,n) count sorted triples representing m/n, allowing repeated denominators. For every ε > 0, [Lean proves the integer-power form](ErdosStraus/PointwisePower.lean) of F(m,n) ≤ C(ε) n^ε √(n/m). [The same exponent holds for the total over all positive m](ErdosStraus/PointwiseScale.lean). Comparing two solutions with a common factor gives a divisibility condition that recovers that factor.

[The remaining question](ErdosStraus/PointwiseExistence.lean) is whether 1/p always has a triple whose denominators are all divisible by 4. The count may still be zero for that particular numerator. [Hu's preprint](https://hexagonmath.org/pdf/2612.02171#page=2) reports a stronger geometric upper bound. We use the elementary scaling identity and make no priority claim.

[Listing solutions in order](research/pointwise.md#how-listing-solutions-can-reveal-prime-factors) also encodes prime factorization. Lean proves that, for any odd N > 1, the first row for 4/N or 4/(3N) reveals the least prime factor of N. The [listing paper](output/pdf/listing.pdf) separates the time between outputs from the total time to enumerate them.

## How many solutions, and what can the sieve prove?

[Guide to the drafts and Lean checks](research/prime-counts.md) · [Build and replay](article/README.md#rebuild)

Our [prime-counting draft](output/pdf/typical-primes.pdf) gives at least a constant times (log p)³ solutions of each type with every denominator distinct, for almost all primes. The [short-window argument](output/pdf/short-windows.pdf) treats primes where both searches have already missed through a growing cutoff. A [separate proposed proof](output/pdf/type-I-mean.pdf) removes the extra log log X in the Type I mean bound of [Elsholtz and Tao](https://arxiv.org/pdf/1107.1010v6#page=5). For composite inputs, [seven allocations of prime factors](output/pdf/allocations.pdf) give an elementary lower bound of order X (log X)⁹ for the total count through X.

The [sieve obstruction](output/pdf/obstruction.pdf) explains why certain estimates on small moduli cannot rule out a single exceptional prime. [Lean checks the finite construction](ErdosStraus/Obstruction.lean) of a distribution with exactly uniform small projections and a guaranteed mass on a specified event. The application to the full congruence family and the growing-parameter estimates above are paper arguments awaiting further review.

## Counting all sorted solutions

[Interval sieve (PDF)](output/pdf/interval-sieve.pdf) · [Example and commands](research/interval.md) · [Lean proof](ErdosStraus/Interval.lean) · [C++17 implementation](interval_sieve.cpp)

For every prime p congruent to 1 modulo 4, Lean proves that each sorted solution is counted exactly once by two families of progressions. The [paper](article/interval-sieve.tex) gives a quasi-linear bit bound for listing the solutions across an interval (N, 2N]. The method finds selected prime divisors in batches, without needing complete factorizations of the rows. The complexity bound is a paper proof. The missing existence step is to show that the count is positive for every remaining prime.

## An exact test for one first denominator

[Read the cycle note](output/pdf/divisor-cycles.pdf) · [LaTeX](article/divisor-cycles.tex) · [General proof](ErdosStraus/IndexSix.lean) · [Prime-factor version](ErdosStraus/IndexSixFactors.lean)

For every prime p > 31 congruent to 1 modulo 8, write x = (p+31)/4 = 2m. If this x works, [at most three prime factors of m](ErdosStraus/ThreeFactors.lean), counted with multiplicity, suffice to certify it alongside the fixed 2. At [p = 765,241](Certificates/Products.lean) all three are necessary. The [complete failure rule](research/orbits.md#the-even-case-at-shift-31) includes seven extra lists when x has only one factor of 2.

For the simpler case p ≡ 1 modulo 16, redefine m = (p+31)/16 and x = 4m. Factor m and raise each prime factor to the fifth power modulo 31, counting repetitions. This x **fails** to extend to an ordered solution exactly when one of the following holds.

* Every value lies in {1, 5, 25}.
* Every value lies in {1, 6, 26}, with at most one 6 and at most one 26.

For 30,241 the values are 1, 1, 6, 26. For 65,521 they are 26, 26. The first prime fails at shift 31 and the second succeeds there. Both have solutions at other shifts. [The general theorem](research/orbits.md) also applies at shift 223 under a different divisibility condition. The unresolved question is whether some shift always works for every remaining prime.

## Delayed Type II solutions and disjoint pairs

[Read the article](output/pdf/paired-primes.pdf) · [LaTeX source](article/paired-primes.tex) · [Lean theorem](ErdosStraus/PairedTheorem.lean) · [Reproduce the checks](article/README.md)

For any fixed positive B and K, we construct an arithmetic progression containing infinitely many primes. Each sufficiently large prime p in it has at least 2K solutions with 6K distinct denominators. In **every** solution with two multiples of p, both multiples exceed Bp. This includes unordered triples and allows repetition in the exclusion. The proof leaves primes outside the constructed class unresolved.

The [exact divisor test](ErdosStraus/DivisorSplit.lean) applies to every positive integer n. For a fixed t, a solution with denominators x, nt, nu exists exactly when some divisor m of n passes the split test at t. [Scaling](ErdosStraus/PairedProducts.lean) transfers the 6K distinct denominators to all multiples of a covered prime. The delay survives products of primes from the selected progression, but doubling creates an index-one solution.

[Lean proves the exact limiting proportion](ErdosStraus/ExactDensity.lean) for every fixed B and K. Requiring K disjoint pairs leaves the density of delayed primes unchanged. At B = 5 the limit among primes 1 modulo 840 is **7/12**. The [integer theorem](ErdosStraus/IntegerDensity.lean) gives almost every positive integer an index-one solution and K later pairs with **6K + 3 distinct denominators**. The article credits Dahan for the paired formulas and Murakami for the study of witness avoidance.

[The density argument](ErdosStraus/PrimePairs.lean) also proves that the fraction of unsolvable primes tends to zero. This qualitative conclusion is known, and [Elsholtz and Tao](https://arxiv.org/pdf/1107.1010#page=7) give stronger lower bounds on solution counts. Density zero is compatible with infinitely many exceptions.

The [worked example](Certificates/Article.lean) uses p = 68,041. The [independent check](Certificates/PairedCheck.lean) derives the case of a billion missed indices and 500,000 pairs from the general theorem.

## Three approaches to existence

[Research notes and Lean results](research/README.md) examine contradiction, counting and an explicit construction. [One divisor gives two solutions](research/paired.md) shows that for any B and K, arbitrarily large primes can defeat the first B choices of the scaled denominator and still have 2K solutions using 6K different integers. [A counting argument](research/abundance.md) uses external sieve estimates to obtain many solutions with no shared denominators for almost all primes. Universal existence is still unresolved here.

A separate bound covers solutions with two denominators divisible by p in about `√(p/8)` rounds using two search indices.

[A stopping rule for both kinds of solutions](research/windows.md) adapts Elsholtz and Tao’s argument to give an explicit cutoff growing like `p^(3/5)`. [A conditional obstruction](research/simultaneous.md) shows how all seven searches could miss for arbitrarily many rounds even when a later solution exists. The latter result assumes a special case of Dickson’s conjecture.

## Start with the geometry

Open [the interactive surface](surface.html) and switch to **2D slice**. With `n = 5` and `x = 2`, try the two marked points and then **Try y = 6**. The third choice gives `z = 7.5`. It lies on the same curve, halfway between two integer heights.

For fixed n, the zero set of `F(x,y,z) = 1/x + 1/y + 1/z − 4/n` in the positive octant is a surface. Fixing x cuts it into a hyperbola. Put `a = 4x − n`, `b = nx` and `t = b/a`, with `a > 0`. Then

```
(y − t)(z − t) = t²
z = t + t²/(y − t)
```

The slope at fixed x is `dz/dy = −(z/y)²`. The curve decreases from an asymptote at `y = t` to the diagonal at `y = z = 2t`. For distinct denominators in increasing order, we need only check integers in `max(x,t) < y < 2t`. The Lean theorem `slice_bounds` proves the two bounds involving t by exact cross multiplication. At `n = 5, x = 2`, only 4, 5 and 6 are in the interval.

The plot uses `s = log(z/y)` to trace the curve with `y = t(1 + exp(−s))` and `z = t(1 + exp(s))`. Each axis has its own linear scale. The exact markers come from enumerating factors, independent of the drawing resolution. The presets show selected x values and a cropped part of each surface.

## What a Taylor series can tell us

[Try the Taylor polynomials](taylor.html). At `n = 5, x = 2`, switch between `y = 5` and `y = 6`. Increasing the degree brings the polynomial closer to the curve in both cases. Only the first point has integer height. The shaded region is excluded by an inequality proved in [Taylor.lean](ErdosStraus/Taylor.lean).

### Move both x and y

The positive part of the surface is the graph of

```
z(x,y) = nxy / (4xy − n(x+y))
```

Take a point we know is always on the real surface, the symmetric point `x = y = z = s = 3n/4`. Write `x = s + U` and `y = s + V`. The Taylor polynomial through degree two is

```
z ≈ s − U − V + (2/s)(U² + UV + V²)
```

The first three terms give the tangent plane. The mixed term UV accounts for changing x and y together. For the full series use the relative changes `u = U/s`, `v = V/s` and put `q = −2(u+v) − 3uv`. Substitution gives

```
z = s(1+u)(1+v) / (1−q)
  = s(1+u)(1+v) (1 + q + q² + q³ + …)
```

The geometric sum converges for `|q| < 1`. Near the center, expand and collect terms of the same total degree in u and v. For instance, `2|u| + 2|v| + 3|uv| < 1` ensures absolute convergence after expanding. The Lean theorem `surface_quadratic` verifies the polynomial and the exact expression left over, whose numerator starts in degree three.

### Fix x and cover the entire ordered curve

With `a = 4x − n > 0`, `b = nx` and `t = b/a`, expand at the point where `y = z = 2t`. Put `h = (2t−y)/t`. The earlier bounds `t < y < 2t` give `0 < h < 1`, so the series converges for every candidate with y < z on this slice.

```
z = t + t²/(y−t) = t + t/(1−h)
  = 2t + th + th² + th³ + …
```

After degree k, the remaining gap is exactly `t h^(k+1)/(1−h)`. Each extra term multiplies this error by h. The Lean theorem `taylor_remainder` proves this finite identity for every degree. The limit follows from the geometric series. The approximation can be very slow near y = t.

### Where the integer constraint enters

At degree one the tangent predicts `z = 4t−y`. The exact curve lies above it by `(2t−y)²/(y−t)`. Put `d = 2b−ay` and `w = ay−b`, both positive. Multiplying the error by a gives

```
a(y+z) − 4b = d²/w
```

For integer y and z, the left side is the positive gap from 4b to a multiple of a. The smallest such gap is `r = a − (4b mod a)`. If 4b is already a multiple of a, the next one is a units away. Hence every integer solution with y < z must satisfy

```
d² ≥ r w
```

At `n = 5, x = 2, y = 6` we have `a = 3, b = 10, d = 2, w = 8, r = 2`. The test would require `4 ≥ 16`. We have ruled out every integer z greater than 6 without computing z. At `y = 5` the test allows the point and the exact height is 10. Passing the inequality alone cannot certify a solution. For example, at `n = 7, x = 2, y = 19` it passes, but the height is 266/5.

## Why three matters

Four terms are immediate if repeats are allowed. Even with distinct terms, the greedy algorithm gives at most four for `n > 4`. Each time we subtract the largest unit fraction that fits a positive remainder `a/b`, we take `1/q` with `q = ceil(b/a)`. Here `ceil` means rounding up to the next integer if needed. The new numerator `aq − b` is strictly smaller than `a`.

Try `4/17`. Greedy takes `1/5` and then `1/29`, leaving `2/2465`. That remainder needs two terms since its reciprocal is not an integer. A slightly smaller second fraction finishes in three terms instead.

```
4/17 = 1/5 + 1/34 + 1/170
```

Two terms cannot always suffice. For `4/17 = 1/x + 1/y`, we would need `(4x − 17)(4y − 17) = 17²`. Both factors would be positive and congruent to 3 modulo 4, but every divisor of `17²` is 1 modulo 4. Thus a proof would give the best possible uniform bound. This is also the first difficult numerator in [Schinzel's broader question](https://www.erdosproblems.com/242) about three terms for fixed numerators and all sufficiently large denominators.

## Run a search and check a proof

Use a fresh login shell, or run `source "$HOME/.elan/env"` once in an existing shell. Lean and Mathlib are pinned to v4.36.0. Python uses only its standard library.

```sh
lake build
python3 search.py 1129
python3 search.py 1201 --lean | lake env lean --stdin
```

[The Lean file](ErdosStraus.lean) states the open problem as `Conjecture`. The proved results include the rational interpretation of the integer equality, scaling, reduction to primes, even inputs, inputs of the form `4k + 3`, and the constructions below. [The Python search](search.py) generates certificates for Lean to check. Lean verifies a successful witness. [The finite criterion](ErdosStraus/Exhaustive.lean) proves what exhaustive failure would require. The implementation of the Python search itself has not been formally verified.

## What has worked

- **Reduce to primes.** If `n = pk`, multiply all three denominators for `p` by `k`. Therefore a smallest counterexample would be prime.
- **Cover arithmetic progressions.** Mordell's identities leave only primes with residues `1, 121, 169, 289, 361, 529` modulo 840. All six are squares. A known obstruction rules out a single polynomial triple valid throughout a coprime square residue class. Any finite list of such progression formulas misses primes congruent to 1 modulo the common multiple of their moduli. This restriction concerns polynomial formulas, not all uses of congruences. See [Elsholtz–Tao, pp. 7–8 and §10](https://arxiv.org/pdf/1107.1010).
- **Bound the exceptions.** Vaughan's sieve bounds the number of possible exceptions below `N` by `N × exp(−c × (log N)^(2/3))` for some `c > 0` and sufficiently large `N`. Its proportion goes to zero, yet the bound still allows exceptions. See [Elsholtz–Tao, p. 3](https://arxiv.org/pdf/1107.1010).
- **Count solutions.** For odd primes, one or two denominators are divisible by the prime. Elsholtz and Tao study these two families and bound the total number of solutions over primes. A large average can coexist with a zero at one prime.
- **Compute.** [Mihnea and Dumitru](https://arxiv.org/pdf/2509.00128) report verification through `10¹⁸` using modular filters. This is a reported finite check. It was not rerun here.

## A way to look for new families

Order `x ≤ y ≤ z`. Then `1/x < 4/n ≤ 3/x`, so `n/4 < x ≤ 3n/4`. Fix `x` and write `a = 4x − n`, `b = nx`. The remaining two terms must sum to `a/b`. Multiplying out gives

```
(ay − b)(az − b) = b²
```

Both factors are positive because `a/b` exceeds each term individually. Try divisors `d ≤ b` of `b²` and set `e = b²/d`. If `a` divides both `b + d` and `b + e`, take `y = (b + d)/a` and `z = (b + e)/a`. The script checks `x ≤ y` too. This works without assuming `a/b` is reduced.

**1129.** The search finds no pairs at `x = 283, 284` and four at `x = 285`. One particularly useful choice is `d = n`, `e = nx²`. Whenever `x + 1 = ak` this gives `y = nk` and `z = nxk`. Substituting `4x = n + a` gives `n + 4 = a(4k − 1)`. In reverse, a factorization `n + 4 = (4i + 3)(4j + 3)` gives `a = 4i + 3`, `k = j + 1` and `x = ak − 1`. This is proved in `of_add_four`.

Here `1129 + 4 = 11 × 103`, so `k = 26`. Keeping 11 fixed and varying the other factor proves the whole family `n = 44t + 29` for `t ≥ 0`.

**1201.** The same construction cannot apply since `1201 + 4 = 5 × 241` and both primes are 1 modulo 4. The search succeeds at `x = 306` with `a = 23` and a different factor pair, giving `4/1201 = 1/306 + 1/21618 + 1/61251`. Here `306 = 3 × 6 × 17` and `23 = 6 + 17`. This suggests the more general rule proved in `of_product`.

Write `x = muv` and `a = 4x − n`. If `u + v = ak`, take `y = nmuk` and `z = nmvk`. Indeed, `1/y + 1/z = (u + v)/(nmuvk) = a/(nx)`. Fixing `m = 3`, `u = 6`, `k = 1` and varying `v = t + 1` proves the whole family `n = 71t + 65`. The earlier construction is the special case `m = u = 1` and `v = x`. Both examples are checked in Lean.

**Next experiment.** For primes in Mordell's six classes, exclude those handled by `of_add_four`. For the survivors, record which divisors of `x²` give a successful pair at the earliest `x`. Separate the cases covered by `of_product` at that first `x` from those where only one denominator is divisible by the prime. For instance, try `python3 search.py 16921`. At `x = 4233` the search finds two pairs, with `d = 17` or `83`, each giving only one denominator divisible by 16921. Look for a sufficient divisibility condition in this group, check it against existing formulas, then prove it using `of_factor_pair`. These starter results illustrate known methods. No novelty is claimed.

## What the generalized Riemann hypothesis gives us

For a prime `p = 1 mod 24`, write the first denominator as `x = (p + q)/4`. Try a prime `q = 3 mod 4` for which `p` is a nonsquare modulo `q`. Quadratic reciprocity lets us exchange the two primes since `p = 1 mod 4`. [Dahan, Theorem 9.14(b)(i), p. 93](https://arxiv.org/pdf/2611.08717) explains how the generalized Riemann hypothesis for quadratic characters guarantees such a prime `q` bounded by a constant times `(log p)²`. The characters needed here are covered by the [verified Dirichlet GRH statements](https://math.mit.edu/~drew/shortgrh/).

Why try this? If all prime factors of `x` are squares modulo `q`, then `p ≡ 4x` is also a square. Every divisor of `(px)²` is then a square modulo `q`, whereas the required remainder `−px` is a nonsquare since `q = 3 mod 4`. Choosing a nonsquare `p` rules out that particular obstacle. We still need a divisor with exactly the right remainder.

For `p = 1201`, the first such prime is 11. Then `x = 303` and `px = 3 × 101 × 1201`. The divisors of `(px)²` have remainders 1 through 9 modulo 11. We need 10. [Lean](ErdosStraus.lean) checks the nonsquare condition, proves the impossibility for every positive pair `y, z`, and checks the successful choice `q = 23`, `x = 306`. These proofs require no GRH assumption.

### Testing the search range

Run `python3 -B shift_test.py`. Among the 158,955 primes in the six Mordell classes between 10 million and 100 million, the first prime shift passing the nonsquare test worked 138,639 times (87.22%). Searching all shifts `q = 4k − 1` up to `k = ceil(1.15 × log₂ p)` found distinct solutions for every prime tested. The largest first successful index was 16, attained first at 90,108,841. These are exact Python computations on a finite sample, separate from the Lean theorems.

The earlier experiment below 10 million used the **rounded** bound on `k = x − floor(p/4)`. The inequality `x − p/4 ≤ 1.15 × log₂ p` is different. At `p = 8,803,369`, the first success is `k = 27`, so `x − p/4 = 26.75` exceeds `1.15 × log₂ p ≈ 26.53`. Only the rounded version survives that example. The GRH estimate has a different scope again. It bounds a candidate shift and does not guarantee a working denominator.

### Revisiting the 20,316 failed choices

Run `python3 -B slice_audit.py`. The old rule picked a single x for each prime. For each failed choice, the script starts again at the smallest possible x and checks the divisors' remainders independently of the original search. A first success occurred **below** the original choice in 17,871 cases and **above** it in 2,445 cases.

Among those same 20,316 primes, 8,065 worked at the smallest possible x, 5,610 first worked at the second x, and 6,641 needed at least the third. These are finite counts. The first two cases admit exact tests described in [Dahan, Theorem 2.9(b)](https://arxiv.org/pdf/2611.08717).

- At `x = (p + 3)/4`, look for a divisor of x with remainder 2 modulo 3. Our Lean proof `first_slice_iff` checks both directions for primes p congruent to 1 modulo 12. If `x = rs` and `r = 3k − 1`, take `y = psk`, `z = ry`.
- At `x = (p + 7)/4`, look for a prime factor of x with remainder 3, 5 or 6 modulo 7. The script cross-checks this published rule in the sample. Lean checks the even-x version in `second_slice_iff`.

## Exact tests for the first four choices

Write `4x = p+a` for a prime p with `2 < a < p`. For primes congruent to 1 modulo 4 the first four possible shifts a are 3, 7, 11 and 15. A success here means a pair of positive integers with `x < y < z`.

[Opposite.lean](ErdosStraus/Opposite.lean) proves that a solution exists at this x exactly when two divisors u and v of `b = px` have a sum divisible by a. Write `u+v = ak`. The two denominators are `kb/u` and `kb/v`, in increasing order. Their reciprocals sum to `(u+v)/(kb) = a/b`. Conversely, factor the divisor of b² from the hyperbola as `d = uw` with u and w dividing b. Write `b = wv`. Then `ay = b+d = w(u+v)`. Since a and b are coprime, a divides u+v.

An equivalent test uses only divisors u and v of **x**. Either a divides `u+v` or a divides `1+4uv`. The second option accounts for pairs with a single factor p in the original test.

- **Shift 3.** For `p = 1 mod 12`, a divisor of x must be 2 modulo 3. Any such divisor suffices.
- **Shift 7.** When x is even, a prime factor of x must be 3, 5 or 6 modulo 7. Any such factor suffices.
- **Shift 11.** For `p = 1 mod 12`, set `m = (p+11)/12`, so `x = 3m`. Form the remainders of all divisors of m modulo 11. The choice fails exactly when all remainders lie in `Q = {1,3,4,5,9}` or all lie in `E = {1,2,6}`. To succeed one must escape both sets. The same divisor can escape both.
- **Shift 15.** Look at prime factors of x modulo 15. The choice fails exactly when they all lie in `{1,2,4,8}` or all lie in `{1,4,7,13}`. If x is even, 2 already escapes the second set. A prime factor with remainder 7, 11, 13 or 14 then suffices and is necessary.

The Lean proofs are in [the original file](ErdosStraus.lean), [SevenFifteen.lean](ErdosStraus/SevenFifteen.lean) and [ShiftEleven.lean](ErdosStraus/ShiftEleven.lean). [FirstFour.lean](ErdosStraus/FirstFour.lean) proves that if shifts 3 and 7 both fail, p is in one of Mordell's six classes modulo 840. If shift 11 also fails, p must be in Q or E modulo 11 because m divides itself and `m ≡ p mod 11`. These restrictions give 42 candidate classes modulo 9240 by the Chinese remainder theorem. Further tests may eliminate some of them.

**Example with p = 2689.** The first three x values fail. At 673 the only prime factor is 1 modulo 3. At `674 = 2 × 337`, both prime factors are in `{1,2,4}` modulo 7. At 675, `m = 225 = 3² × 5²` has all divisors in Q. Next `676 = 2² × 13²`, and `2+13 = 15`. Dividing `2689 × 676` by 13 and by 2 gives the other two denominators. Lean checks all four statements in `first_hit_2689`.

```
4/2689 = 1/676 + 1/139828 + 1/908882
```

**Why repeated factors matter at 11.** Q is closed under multiplication. For E, the only allowed prime factor remainders are 1, 2 and 6, with at most one occurrence each of 2 and 6, counting multiplicities. Two 2s produce 4, two 6s produce 3, and one of each produces 1 modulo 11. The Lean theorem uses all divisors. The Python check also compares this shorter prime factor rule. [Bebeshin's preprint](https://aixiv.online/abs/2611.03240) studies a related restricted shift-11 test. No priority claim is made here.

### Reproduce the check

Run `python3 -B third_slice.py`. In the 158,955-prime sample, the criteria for shifts 11 and 15 agreed with the original divisor search. The first nonresidue choice and the first two x values all failed for 6,641 of these primes.

| Outcome for those 6,641 primes | Count |
| --- | ---: |
| Third x worked | 2,388 |
| Third failed and fourth worked | 1,779 |
| Both failed, a later x worked in the earlier search | 2,474 |

At shift 11, the ten possible nonzero remainders of divisors of **px** form five pairs summing to 11. Six different remainders force a pair. This simple guarantee explains 2,380 of the 2,388 successes. The other eight had a pair among just four remainders. Among the 4,253 third-choice failures, 2,744 fell under Q and 1,509 under E, counting any overlap under Q. These counts describe the selected finite sample. A proof of the conjecture still needs to guarantee at least one successful choice for every input.

## Can the Taylor remainders force a solution?

[Gap.lean](ErdosStraus/Gap.lean) gives an exact test. Let p be prime, set `a = 4x−p`, `b = px` and assume `0 < a < p`. Because a and b are coprime, `ayz = b(y+z)` forces a to divide the sum of the two remaining denominators. Call the quotient t. This integer t is a new index, separate from the real center used in the Taylor expansion above.

```
y + z = at
yz    = bt
e     = a(y+z) − 4b = a²t − 4b
(z−y)² = (y+z)² − 4yz = t e
```

The Taylor error e must therefore lie in a prescribed remainder class modulo a². In addition, multiplying it by t must give a positive perfect square. Conversely, if `t > 0` and `(at)² − 4bt = k²` for an integer k > 0, then

```
y = (at−k)/2
z = (at+k)/2
```

Both numerators are even because their squares agree modulo 4. The product is positive and `y > b/a > x`. This proves both directions. The missing step for the full conjecture is a guarantee that some x and t work for every prime under consideration.

### Three ways to look for integer points

For primes `p = 1 mod 4` in the six classes, round j starts at 1. Each route checks a different quantity.

1. **First denominator.** Set `x = floor(p/4)+j`. Check divisors of `(px)²` as above.
2. **Multiplier.** Set `m = j`. Look across all x for triples with `y=pY` and `z=pZ`. Dividing out p gives `Y+Z = am` and `YZ = xm`. Thus t equals pm and `(Z−Y)² = (am)² − 4xm`. Eliminating x by `4x=p+a` gives a single factorization.
3. **Last denominator.** Set `v = 4j−1`, `Z = (pv+1)/4` and `z = pZ`. Check divisors of Z². This targets the solutions where only z is a multiple of p.

For the multiplier route, the exact test is

```
(4Y−1)(4Z−1) = 4pm+1,    0 < Y < Z,    m divides Y².
```

The divisibility condition follows from `Y² = Y(Y+Z)−YZ`. Conversely the factorization gives `4YZ = Y+Z+pm`. Multiply by Y to get `YZ = 4Y²Z − Y² − pmY`, so the condition guarantees the integer `x = YZ/m`. Every such factor pair gives a solution. At m = 1, p = 1129 fails for every x because `4p+1 = 4517` is prime. Yet the original equation has solutions, including one at x = 285. This factorization also appears in [Elsholtz–Tao, equation (2.21)](https://arxiv.org/pdf/1107.1010#page=14) with `m = c²d`. [Multiplier.lean](ErdosStraus/Multiplier.lean) verifies the criterion and the 1129 obstruction.

Why do the searches complement each other? The positive square requires `a²m > 4x > p`. If `A²M ≤ p`, no single solution can lie in both `a ≤ A` and `m ≤ M`. This is the theorem `separated_windows`. It separates the searches without guaranteeing success in either.

For the last-denominator route, substitute `z = pZ` to get `(4Z−1)xy = pZ(x+y)`. If p divides neither x nor y, then p divides `4Z−1`. Consequently v is an integer and `vxy = Z(x+y)`. The exact test is a divisor d of Z² with `0 < d < Z` and `v` dividing `Z+d`. Recover `x = (Z+d)/v` and `y = (Z+Z²/d)/v`. See [Largest.lean](ErdosStraus/Largest.lean).

### A counterexample to a search bound

The two-search rule using x and m succeeded within 15 rounds on 179,468 primes in the six classes up to 100 million. At p = 106,376,209 it takes 18 rounds. The last-denominator route handles this example in round 3.

Running all three routes on the original sample, every prime had a solution within eight rounds. Only 30,795,601 needed round eight. Then we tested outside that sample.

| Prime p | First x round | First m round | First z round |
| ---: | ---: | ---: | ---: |
| 8,803,369 | 27 | 4 | 4 |
| 30,795,601 | 8 | 11 | 8 |
| 106,376,209 | 18 | 34 | 3 |
| 1,411,628,761 | 12 | 10 | 9 |

Rounds count how far we search in each parameter. Factorization costs vary and a combined round can do three tests. The last row defeats the eight-round rule. In round nine, `v = 35` and `Z = 12,351,751,659`. One of the solutions is

```
4/1411628761 = 1/626992470 + 1/807304030 + 1/17436087890573864499
```

### What would a counterexample to Erdős–Straus take?

[Exhaustive.lean](ErdosStraus/Exhaustive.lean) proves `counterexample_iff` with no prime restriction. For any n ≥ 2 a counterexample requires failure at every pair in the finite range

```
n < 4x ≤ 3n
x ≤ y
nx < (4x−n)y ≤ 2nx
```

At each such pair the only possible z is `nxy / ((4x−n)y−nx)`. An integer quotient suffices. Repeated denominators are included. If the conjecture fails, its smallest counterexample must be prime by the scaling argument. Missing every pair in a chosen short window says nothing decisive about the remaining pairs.

### Reproduction

```sh
lake build
python3 -B -m unittest -v test_windows
python3 -B multiplier_search.py
clang++ -O3 -std=c++17 -o /tmp/es-stress-windows stress_windows.cpp
/tmp/es-stress-windows 0 100000000 8
/tmp/es-stress-windows 100000000 2000000000 8 first
lake env lean Certificates/Eight.lean
```

[Python](multiplier_search.py) reconstructs the witnesses and checks each by cross multiplication. [The small tests](test_windows.py) compare those searches with direct square and curve tests. [The C++ scan](stress_windows.cpp) independently propagates divisor remainders. Its `first` option stops at the first prime missed. [The separate Lean certificate](Certificates/Eight.lean) checks the particular prime, factor lists, the failed rounds and an explicit successful triple. The interval-wide counts remain computational evidence.

## How far must the search go?

For a prime p with remainder 1 modulo 4, [Depth.lean](ErdosStraus/Depth.lean) proves a stopping rule. Add a fourth route to the three above. If a solution exists, at least one of the four routes succeeds by round K whenever

```
A = 4K + 3
A³ > p² + (2p+1)A + 1.
```

Use the smallest positive K satisfying this inequality. The cutoff grows like `p^(2/3) / 4`, since the leading balance is `(4K)³ ≈ p²`. A simpler sufficient condition, also verified in Lean, is `16K³ ≥ p²`. This counts rounds. The cost per round includes factoring integers as large as `p²+4K`. For context, [Elsholtz and Tao, Remark 3.1](https://arxiv.org/pdf/1107.1010#page=18) give different algorithms for finding all solutions, with expected running times of `p^(3/5+o(1))` and `p^(2/5+o(1))` for the two types.

### How the fourth route works

Fix the positive integer `j = 4xy − p(x+y)`. The original equation gives `jz = pxy`. Completing the product gives a way to find both smaller denominators at once.

```
(4x − p)(4y − p) = p² + 4j
```

For each factor pair `f < g` on the right, try `x = (p+f)/4`, `y = (p+g)/4` and `z = pxy/j`. Keep only integers with `x < y < z`.

For instance, at p = 37 the cutoff is K = 3. Round 2 factors `37² + 8 = 27 × 51`, giving

```
4/37 = 1/16 + 1/22 + 1/6512.
```

This particular point would appear at round 7 by x and round 5 by z. The multiplier route cannot reach it because 37 does not divide 22. Other points for 37 can be found sooner.

### Why an exhaustive cutoff exists

Order the denominators. For these primes, equality of two denominators would give `(2u−p)(4v−p) = p²`, impossible because every divisor of p² is 1 modulo 4. Also `x < p` and p divides z. Write `z = pZ` and `a = 4x−p`. If the first K choices for x have failed then `a ≥ A`.

* If `y = pY`, the multiplier m divides Y² and `aY < 2x`. Hence `a²m < 4x²`.
* Otherwise `4Z = pv+1`, and missing the first K last-denominator choices forces `v ≥ A`. The pair parameter j satisfies `x+y = vj` and `xy = Zj`. Eliminating y gives `(av−1)j = 4x²`.

In both cases, the remaining parameter t (m or j) satisfies `(Aa−1)t ≤ 4x²`. The proof also gives `a ≤ p`. Since `(p+a)²/a` decreases for `A ≤ a ≤ p`, substituting `4x = p+a` gives

```
4(A²−1)t ≤ (p+A)².
```

The cutoff inequality is precisely `(p+A)² < 4(A²−1)(K+1)`. Thus `t < K+1`. A solution cannot escape all four searches.

[Reduction.lean](ErdosStraus/Reduction.lean) combines this with scaling, the elementary cases and the first two slices. The theorem `conjecture_iff_mordell_depth` leaves one universal question. For **every** prime p in the six classes, does at least one round j work while `(4j−1)³ ≤ p² + (2p+1)(4j−1) + 1`? The cutoff proves when to stop for each p. Proving that a hit must occur remains open here.

### Which rounds can we skip?

[PairFilter.lean](ErdosStraus/PairFilter.lean) proves that a fourth-route hit with `0 < j < p` requires j to be a quadratic nonresidue modulo p. In other words, if an integer square has remainder j upon division by p, skip the fourth route at j.

The key steps are that j divides x² and that `p² ≡ −4j (mod a)`. As a is 3 modulo 4 and coprime to p, the Jacobi symbol `(j/a)` is −1. Each prime factor of j divides x, so quadratic reciprocity transfers this sign to `(j/p)`. In all six classes, 2, 3, 5 and 7 are squares modulo p. Every number from 1 through 10 is therefore a square modulo p. The first ten rounds never require the fourth factorization in those classes.

### The first twelve-round example in the scan

[The large scan](three_routes_1e11.txt) covers all 128,671,219 primes up to 100 billion in the six classes. The three-route scan found 30 that needed at least nine rounds. Python independently checked the prime and the first successful round for each route on all 30 and verified 90 triples by cross multiplication. It also checked that the fourth route left each earliest round unchanged. The upper limit and counts are computational results.

[The Lean certificate](Certificates/Twelve.lean) proves the individual result for p = 51,586,428,721. All four routes fail in rounds 1 through 11. Round 11 on the fourth route is excluded because p has remainder 25 modulo 44, so 11 is a square modulo p. At round 12 the first denominator gives

```
4/51586428721 = 1/12896607192 + 1/14177202254050857623 + 1/9081422231742598572264.
```

This disproves an eleven-round guarantee. Whether any fixed number of rounds works for all p is unresolved by this experiment.

### Reproduce the bound and the large scan

```sh
lake build
lake env lean Certificates/Twelve.lean
python3 -B depth_search.py 37 1411628761 51586428721
python3 -B -m unittest -v test_depth test_windows
clang++ -O3 -std=c++17 -pthread -o /tmp/es-three-routes three_routes.cpp
/tmp/es-three-routes selftest
/tmp/es-three-routes 0 100000000000 5
```

[depth_search.py](depth_search.py) uses integer binary search for the cutoff. Plain Python uses trial division. Running with `uv run depth_search.py` enables SymPy for larger inputs below 2⁶⁴. [The tests](test_depth.py) compare the bound and the fourth search against direct enumeration of all 2,078 ordered triples for the 80 primes congruent to 1 modulo 4 below 1,000. [The C++ scanner](three_routes.cpp) computes the first three routes and lists the late cases. The full scan can take several minutes. Lean checks the mathematics and the individual certificate separately from these programs.

## Reading order

The links below point to the original sources. Downloaded PDFs stay local.

1. [Bloom & Elsholtz, Egyptian fractions](https://www.math.tugraz.at/~elsholtz/WWW/papers/bloom-elsholtz-naw5-2022-23-4-237.pdf). Start on printed p. 238 for an English introduction.
2. [Erdős, 1950](https://users.renyi.hu/~p_erdos/1950-02.pdf#page=4). Hungarian, with the conjecture on PDF page 4.
3. [Ionascu & Wilson](https://arxiv.org/pdf/1001.1100) · [arXiv](https://arxiv.org/abs/1001.1100). Elementary identities and the choice of smallest denominator.
4. [Elsholtz & Tao](https://arxiv.org/pdf/1107.1010) · [arXiv](https://arxiv.org/abs/1107.1010). Read the introduction before the technical estimates.
5. [Mihnea & Dumitru](https://arxiv.org/pdf/2509.00128) · [arXiv](https://arxiv.org/abs/2509.00128). Four pages on large-scale verification.
6. [Dahan](https://arxiv.org/pdf/2608.24035) · [arXiv](https://arxiv.org/abs/2608.24035). A 2026 preprint on search depth. Section 2 studies the divisor test with a fixed choice of `4x − n`.
7. [Dahan, Composite witness sieves](https://arxiv.org/pdf/2611.08717) · [arXiv](https://arxiv.org/abs/2611.08717). Section 9 connects prime shifts and quadratic nonresidues.
8. [Bradford & Ionascu, A Geometric Consideration of the Erdős–Straus Conjecture](https://arxiv.org/pdf/1411.3403) · [arXiv](https://arxiv.org/abs/1411.3403). A geometric investigation of which integer pairs can occur.
