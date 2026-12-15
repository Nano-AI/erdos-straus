# What can a count tell us about one prime?

The conjecture asks whether there is a solution for **each** integer n ≥ 2. If a prime divisor p of n has a solution, multiplying the three denominators by n/p gives a solution for n. So it would suffice to rule out a prime with zero solutions. The [two exact tests](products.md) make the remaining question precise.

The papers below are working drafts. The links to Lean identify the finite statements checked in this repository. The estimates as the variables grow are arguments on paper. They have had internal checks and have no claim of priority or external peer review.

## Three different questions

* A **mean** counts all solutions across many inputs and divides by the number of inputs. A few inputs with many solutions could make the mean large.
* A statement for **almost all primes** allows an exceptional set, even an infinite set, as long as its proportion tends to zero.
* A **pointwise lower bound** of one would settle the problem. Even the strongest counting estimates below allow some prime to have zero solutions.

The two types refer to how many denominators are divisible by p. For instance,

```
4/7 = 1/3 + 1/6  + 1/14     (Type I)
    = 1/2 + 1/21 + 1/42     (Type II).
```

The six denominators are different. Let D(p) be the largest k for which we can choose k solutions of each type with all 6k denominators different. This is stricter than just counting triples.

## How many solutions can we choose at once?

[Disjoint solutions for almost all primes](../output/pdf/typical-primes.pdf) · [LaTeX](../article/typical-primes.tex) · [Lean certificates](../Certificates/Windows.lean)

Fix any J > 0. The proposed lower bound is D(p) ≥ c_J (log X)³ for all but a proportion O_J((log X)^(−J)) of the primes in (X−h, X]. It applies uniformly for X^(1−δ) ≤ h ≤ X/2 with some fixed δ > 0. The constants may depend on J. All logarithms here are natural. The paper also treats the subset of primes congruent to 1 modulo 840 where the two searches both miss through an earlier cutoff B.

A short product row supplies three denominators, including a multiple p·k with 4k congruent to 1 modulo p. No multiple from a Type II triple can have that residue. [MultipleClass.lean](../ErdosStraus/MultipleClass.lean) proves this for a general numerator. [WindowPacking.lean](../ErdosStraus/WindowPacking.lean) proves the full count of distinct denominators given size and uniqueness conditions on the selected rows. The proof of how many such rows occur uses prime distribution and moments outside Lean.

[Akaka, v0.8, Theorem 2](https://zenodo.org/records/22905042/files/prime-abundance-preprint-v0.8.pdf#page=3) gives at least a constant times (log X)³/m strict Type II triples for m/p outside O(mX/(log X)⁴) primes in (X, 2X]. A single m between 4 and (log X)³ is fixed for the block. [Section 13 of our draft](../output/pdf/typical-primes.pdf#page=13) derives a spacing consequence from his parameters. The denominators remain pairwise distinct after removing all factors of p. The main result proposed in our draft treats numerator 4 and requires separation across both types together. We have not independently replayed Akaka's formal development.

## What if we let the numerator vary?

[Counts across numerators](../output/pdf/composite-upper.pdf) · [LaTeX](../article/composite-upper.tex)

Write F₃(n) for the total number of sorted triples over all positive numerators with denominator n. The proposed elementary bound on the sum of F₃(n) through X is O_ε(X^(5/4+ε)). For a fixed numerator m in the range 1 to 3X, the bound gains an additional factor of m^(−3/4). The paper gives deterministic enumeration bounds and separately discusses a stronger geometric claim in the literature.

One can also count each numerator once, however many triples it has. For each fixed 0 < η < 1, Section 7 restricts to m between n^(η/4000) and n^η with additional size and divisibility conditions on the triple. Even with these restrictions the proposed lower bound over odd n in (X/2, X] is a constant times X (log X)¹⁰ for coprime pairs (m,n), or X (log X)¹¹ allowing a common factor. A large count across numerators alone gives no guarantee for m = 4.

## Can small character values predict the first success?

[Character comparison](../output/pdf/characters.pdf) · [Source](../article/characters.tex) · [Examples](../test_shortcuts.py)

The paper compares sets of primes with matching values of every Dirichlet character of bounded order whose modulus has prime factors at most 4B. Arbitrary powers of those primes are allowed. Some primes miss both tests through B, while others have counts of orders B log B and B in the two tests. Both groups have later solutions. The result limits predictions based on this restricted information. The examples check particular shortcuts.

## How big is the average over primes?

[Type I mean](../output/pdf/type-I-mean.pdf) · [LaTeX](../article/type-I-mean.tex) · [Lean certificates](../Certificates/PrimeMean.lean)

Let f_I(p) count ordered Type I triples with the multiple of p placed first. [Elsholtz and Tao, Theorem 1.1 and the discussion on page 5](https://arxiv.org/pdf/1107.1010v6#page=5) bound its sum over primes through X from below by a positive constant times X (log X)² and from above by a constant times X (log X)² log log X. They conjecture that the extra log log X can be removed. Our draft proposes a proof. Combined with their lower bound, this would put the average between two positive multiples of (log X)³. This would give the growth rate, with no claim about an exact leading constant.

For the arithmetic, write the two ordinary denominators in weakly increasing order as x and y, and the third as p·k. [MeanParameters.lean](../ErdosStraus/MeanParameters.lean) gives a bijection. For numerator 4 the main identities are

```
x = a c d,   y = b c d,   k = a b d,   a ≤ b,   d squarefree,
4 a c d = p + f,          e f = 4 a² d + 1,     c e = a + b.
```

The row also requires positivity and p not dividing x. The proof works for either odd prime class and allows repeated denominators. At p = 7 the first example uses (a,b,c,d,e,f) = (1,2,3,1,1,5). The article puts p·k first, so its names for the three denominators differ.

The difficult range has too few choices of c for the original progression estimate to save enough. The paper changes the variable being counted. In one range the factorizations correspond to points on the upper half-plane. [MeanMatrix.lean](../ErdosStraus/MeanMatrix.lean) checks the integral matrix identities, including the trace gap for distinct points. [MeanLocal.lean](../ErdosStraus/MeanLocal.lean) counts the points modulo a prime and those that meet a linear constraint. The orbit count, spectral estimates, sieve bounds and analytic summation still require mathematical review.

## What if both searches have already failed?

[The short window](../output/pdf/short-windows.pdf) · [LaTeX](../article/short-windows.tex) · [First-hit definitions](joint-depth.md)

Condition on p congruent to 1 modulo 840 and failure of both tests through B. Try the next B/log B indices. For B tending to infinity and log B ≤ κ (log X)^(1/4) with sufficiently small κ, the draft gives at least a constant times log B disjoint solutions of each type, apart from a conditional proportion O(B^(−c)) for some c > 0. The theorem gives a range of other widths as well. The complementary estimate on waiting time averages over the starting cutoff.

The issue is dependence. A new test and an old test can use the same prime factor of their moduli. [WindowFresh.lean](../ErdosStraus/WindowFresh.lean) checks that for the selected rows, a hit at that coordinate is compatible with failure of every earlier test that reads it. This says nothing about earlier tests that use only other coordinates.

## Why a sharper sieve alone may not settle the conjecture

[Limits of the congruence sieve](../output/pdf/obstruction.pdf) · [LaTeX](../article/obstruction.tex) · [Lean certificates](../Certificates/Obstruction.lean)

Suppose we estimate the number of misses by a nonnegative weight that is at least one on every surviving residue class. Require the weight to be built from tests of limited combined modulus. The paper allows a wider class in which each Fourier term uses distinct prime factors of product at most ξ, with no limit on their powers. The bound applies to weights valid on the entire finite residue group.

The central example is a probability distribution that looks exactly uniform whenever we inspect coordinates of combined cost within the budget, yet puts appreciable mass on simultaneous failure. Such an observer cannot distinguish that distribution from uniform. It must assign enough weight to cover its surviving mass.

[Refresh.lean](../ErdosStraus/Refresh.lean) controls the density when some coordinates are replaced by fresh uniform samples. [Extrapolate.lean](../ErdosStraus/Extrapolate.lean) uses forward differences to recover the value of a degree-k polynomial at one from values in [0, 1/2] at cost at most 8^k. This gives an alternative to interpolation in the draft. [Obstruction.lean](../ErdosStraus/Obstruction.lean) proves the finite statement `Process.small_marginals`. From mass m of paths of weighted cost at most t, we get a probability law with exact low-cost marginals and event probability at least m / (8^k exp(2t)).

For all tests through B, the draft estimates the smallest possible mean of a majorant as exp(−Θ(min((log B)³, (1+log ξ)^(3/4)))). The analytic argument supplies the path-cost estimates, the link to character conductors and the matching construction. For ξ a fixed power of X, even the lower bound exp(−C(log X)^(3/4)) decreases too slowly to turn a count on the scale X/log X into less than one. The theorem limits these global weights. It supplies **no lower bound on the number of actual counterexamples**. An argument using additional relationships among integer representatives could escape this restriction.

## What changes for composite inputs?

[Seven allocations](../output/pdf/allocations.pdf) · [LaTeX](../article/allocations.tex) · [Lean certificates](../Certificates/Composite.lean)

A prime factor of n can divide just one of the denominators, any two, or all three. That gives seven nonempty subsets. Assign a whole prime power to a subset and use its divisibility pattern to recover the choice. The construction uses the order x < z < y.

| Factor | Denominators divisible by its primes in the construction |
| --- | --- |
| D | x, y, z |
| A | x, z |
| L | x, y |
| G | y, z |
| S | x |
| B | y |
| C | z |

For any fixed 0 < η < 1, count only triples with 0 < 4x−n ≤ n^η and n^(2−η) < z < y < n^(2+η). The draft gives two lower bounds.

* The total over odd n in (X/2, X] is at least a positive constant times X (log X)⁹. The elementary proof has six harmonic sums from the factors of n and three from the denominator construction.
* For any fixed ε > 0, almost every integer n has at least (log n)^(3+log 7−ε) such triples. A typical n offers about log log n primes that can be assigned independently. The seven choices multiply the count by roughly 7^(log log n) = (log n)^(log 7).

[Elsholtz and Tao, Remark 1.3](https://arxiv.org/pdf/1107.1010v6#page=5) record an earlier sixth-power lower bound credited to Heath-Brown. [Heath-Brown's original height problem](https://arxiv.org/pdf/math/0210333) bounds all four coordinates. Here the two larger denominators can be close to n². An upper bound in the original height problem does not apply at height X to those triples.

[AllocationHit.lean](../ErdosStraus/AllocationHit.lean) builds a solution under the stated arithmetic tests. [AllocationPoint.lean](../ErdosStraus/AllocationPoint.lean) proves the equation, order under two inequalities and unique recovery. The density and total counts are paper arguments. A set containing every prime can still have density zero in the integers.

## Reproduce the checks

See the [build guide](../article/README.md#rebuild). [test_prime_counts.py](../test_prime_counts.py) checks the prime parametrization against the original equation, the matrix and finite-field identities, collisions with earlier tests and examples with all seven factors. [test_obstruction.py](../test_obstruction.py) checks interpolation and the distributions in exact rational arithmetic.
