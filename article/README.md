# Erdős–Straus papers and verification guide

## Transferring solutions between the two types

[Guide and examples](../research/transfers.md) · [Lean checks](../Certificates/Transfers.lean) · [Tests](../test_transfers.py)

| Paper | Source | Scope |
| --- | --- | --- |
| [Transfers between the two types](../output/pdf/transfers.pdf) | [LaTeX](transfers.tex) | Lean covers normalization, the descent, the quadratic sign and the criterion for an integral complement. The classification by Lucas sequences and the averages are paper proofs. |
| [Different factorizations](../output/pdf/mixed.pdf) | [LaTeX](mixed.tex) | Lean bounds the number of oriented rows through T by Oε(T^(2/3+ε)). The improvements to 3/5 and 11/19 and the distribution arguments are on paper. |
| [Sparse families of progressions](../output/pdf/sparse.pdf) | [LaTeX](sparse.tex) | Lean verifies the arithmetic reduction, the [fixed patterns](../ErdosStraus/MixedCRT.lean), [disjointness](../ErdosStraus/MixedPacking.lean) and [joint prime densities](../ErdosStraus/MixedDensity.lean). The growing-list and sieve estimates are paper proofs. |
| [Spacing of shared products](../output/pdf/spacing.pdf) | [LaTeX](spacing.tex) | Paper argument for the 9/28 exponent in the count for pairwise coprime products. |

## Changing coefficients and comparing products

[Guide and examples](../research/flips.md) · [Lean checks](../Certificates/Flips.lean) · [Tests](../test_flips.py)

| Paper | Source | Scope |
| --- | --- | --- |
| [Changing one coefficient](../output/pdf/flips.pdf) | [LaTeX](flips.tex) | Lean checks the normal form, sharp bounds, all five alternatives and examples at 317,209 and 738,499,129. The mean and the implications of Dickson's conjecture are paper arguments. |
| [Isolated targets](../output/pdf/isolated.pdf) | [LaTeX](isolated.tex) | Paper bounds for primes where only boundedly many targets admit another integral choice, with variants in fixed progressions. |
| [Unequal ratios](../output/pdf/ratios.pdf) | [LaTeX](ratios.tex) | Paper proof for prescribed ratios, a uniform exclusion of nondegenerate pairs and disjointness. |
| [Spacing for different factorizations](../output/pdf/mixed-spacing.pdf) | [LaTeX](mixed-spacing.tex) | Paper improvement of the general count to the exponent 87/151. |

## Powers, denominator formulas and exchanges

| Paper | Source | Scope |
| --- | --- | --- |
| [One prime, all positive exponents](../output/pdf/towers.pdf) | [LaTeX](towers.tex) | [Lean](../Certificates/Towers.lean) checks the fixed-count density theorem and a concrete infinite collection. The growing ranges are paper estimates. [Guide](../research/towers.md) |
| [Powers of a fixed base](../output/pdf/powers.pdf) | [LaTeX](powers.tex) | [Lean](../Certificates/Powers.lean) covers counts for every multiple and simultaneous choices for pure powers. [Guide](../research/powers.md) |
| [Prime powers and lower exponents](../output/pdf/descent.pdf) | [LaTeX](descent.tex) | Paper estimates and exclusions against all lower exponents for fixed n |
| [One coordinate of a solution](../output/pdf/coordinate.pdf) | [LaTeX](coordinate.tex) | [Lean](../Certificates/Coordinate.lean) checks the quadratic reduction, square obstruction and examples. [Guide](../research/coordinates.md) |
| [Cubic terms and descent](../output/pdf/cubic.pdf) | [LaTeX](cubic.tex) | [Lean](../ErdosStraus/CoordinatePolynomial.lean) covers three bounded coefficients through height 11 under the stated residue and size hypotheses. See Section 5 for the scope of the descent. |
| [Three bounded coefficients](../output/pdf/tail.pdf) | [LaTeX](tail.tex) | [Lean](../ErdosStraus/CoordinateSharp.lean) verifies the two examples of minimum height 16. The exceptional counts are paper arguments. |
| [Exchanging two denominators](../output/pdf/exchanges.pdf) | [LaTeX](exchanges.tex) | [Lean](../Certificates/Exchange.lean) checks the closed component and isolated target. The general path and counting theorems are paper arguments. [Guide](../research/exchanges.md) |

## Delayed Type II solutions and disjoint pairs

[Six-page PDF](../output/pdf/paired-primes.pdf) · [LaTeX source](paired-primes.tex) · [Lean theorem](../ErdosStraus/PairedTheorem.lean)

We ask how long it can take to find a representation of 4/p with denominators x, pt, pu. For any fixed positive B and K, one reduced residue class contains infinitely many primes for which both indices exceed B in **every** such solution. Each sufficiently large prime in the class also has K linked pairs of solutions using 6K distinct denominators.

For primes congruent to 1 modulo 840, Lean proves that the limiting fraction with no such index through 5 is **7/12**, even when we require any fixed K disjoint pairs. For every fixed B, almost every prime in this class that passes the B exclusions has the required pairs. This leaves open the possibility of exceptional primes and gives no uniform estimate when B or K grows with the counting limit.

## Companion note on divisor cycles and Type I solutions

[Divisor cycles, PDF](../output/pdf/divisor-cycles.pdf) · [LaTeX](divisor-cycles.tex) · [Examples and proof guide](../research/orbits.md)

The first part asks when a chosen x extends to a solution. The cyclic bound and exact short-period criterion are in [CyclicBlock.lean](../ErdosStraus/CyclicBlock.lean). The general classification and its prime-factor version are in [IndexSix.lean](../ErdosStraus/IndexSix.lean) and [IndexSixFactors.lean](../ErdosStraus/IndexSixFactors.lean). The [two specializations](../ErdosStraus/ShiftThirtyOne.lean) and [certificates](../Certificates/DivisorOrbit.lean) cover shifts 31 and 223 and the limitation of the two-list test when x has only one factor of 2. [ThreeFactors.lean](../ErdosStraus/ThreeFactors.lean) supplies the exact rule for all even x at shift 31. The general result one power of 2 below the short-cycle threshold is a paper proof.

The second part compares different first denominators. [A descent](../ErdosStraus/NoSwap.lean) gives [a unique integer for each Type I solution](../ErdosStraus/ProductTriple.lean) and [the prime density for a fixed integer](../ErdosStraus/ProductDensity.lean). [ProductFirst.lean](../ErdosStraus/ProductFirst.lean) forces the first success through the product alone. The simultaneous first success in Section 14 is a paper argument. The [guide](../research/products.md) derives the [two tests](../ErdosStraus/Adjacent.lean), explains why the first success can be arbitrarily late and describes [the exact density for fixed patterns](../ErdosStraus/AdjacentDensity.lean). [Certificates/Products.lean](../Certificates/Products.lean) checks the sharp example at 765,241, the fraction 1/6 and the axiom dependencies. [test_products.py](../test_products.py) compares the implementation with independent searches.

## Interval sieve

[PDF](../output/pdf/interval-sieve.pdf) · [LaTeX](interval-sieve.tex) · [Proof guide and reproduction](../research/interval.md)

[Interval.lean](../ErdosStraus/Interval.lean) combines the Type I and Type II progressions in a bijection with all sorted triples at each prime congruent to 1 modulo 4. [BatchTree.lean](../ErdosStraus/BatchTree.lean) verifies the group test, traversal and divisor generation rules. The deterministic quasi-linear bit bound is a paper argument. The implementation uses C++17 with GMP. The [tests](../test_interval.py) compile it separately and report a skip if the compiler or GMP is unavailable.

## Simultaneous delays

[PDF](../output/pdf/joint-depth.pdf) · [LaTeX](joint-depth.tex) · [Proof guide](../research/joint-depth.md)

[JointDepth.lean](../Certificates/JointDepth.lean) checks the arithmetic, both prescribed first indices, the density with fixed parameters and four numerical examples. [JointAnalytic.lean](../Certificates/JointAnalytic.lean) checks the abstract finite sieve and character-sum transfer with explicit hypotheses. Estimating the inputs and deducing the bounds with growing cutoff are paper arguments.

## Counts over primes and integers

[Guide to the claims and their limitations](../research/prime-counts.md). These are working drafts. The Lean certificates cover the specified finite steps. The analytic bounds are paper arguments.

| Paper | Source | Finite checks |
| --- | --- | --- |
| [Short windows after two searches miss](../output/pdf/short-windows.pdf) | [LaTeX](short-windows.tex) | [Rigidity and fresh coordinates](../Certificates/Windows.lean) |
| [Disjoint solutions for almost all primes](../output/pdf/typical-primes.pdf) | [LaTeX](typical-primes.tex) | [Disjointness and exact count](../Certificates/Windows.lean) |
| [Type I mean over primes](../output/pdf/type-I-mean.pdf) | [LaTeX](type-I-mean.tex) | [Parametrization, integral matrices and finite fields](../Certificates/PrimeMean.lean) |
| [Limits of global congruence weights](../output/pdf/obstruction.pdf) | [LaTeX](obstruction.tex) | [Finite resampling, extrapolation and uniform marginals](../Certificates/Obstruction.lean) |
| [Seven allocations of prime factors](../output/pdf/allocations.pdf) | [LaTeX](allocations.tex) | [Construction, order and unique recovery](../Certificates/Composite.lean) |
| [Counts across all numerators](../output/pdf/composite-upper.pdf) | [LaTeX](composite-upper.tex) | Paper bounds on total counts, distinct numerators and enumeration |
| [Character values and early solutions](../output/pdf/characters.pdf) | [LaTeX](characters.tex) | [Numerical examples](../test_shortcuts.py) and paper proofs |

## Pointwise counts

[The square-root theorem](../output/pdf/differences.pdf) · [Source](differences.tex) · [Proof guide](../research/pointwise.md) · [Lean checks](../Certificates/Pointwise.lean)

The three-term estimates for individual fractions and across all numerators are checked as integer-power inequalities in Lean. The expected listing algorithm and longer sums are paper proofs. An [alternative proof by modular inverses](../output/pdf/pointwise.pdf) ([source](pointwise.tex)) gives a weaker exponent of 7/12. See the proof guide for Hu's stronger reported geometric bound and the precise verification boundary.

[Deterministic listing](../output/pdf/listing.pdf) · [Source](listing.tex) · [Conditional appendix](listing-conditional.tex) · [Lean checks](../Certificates/Listing.lean)

The Lean checks cover the first row of solutions and the recovery of a least prime factor. The bit bounds, lattice algorithm and conditional appendix are paper arguments.

## Rebuild

Run these commands from the repository root with the pinned Lean and Mathlib 4.36.0 toolchain, Python 3.9 or later, and a full TeX Live distribution. The PDFs were compiled with pdfLaTeX and latexmk on TeX Live 2026. On a fresh checkout, `lake exe cache get` fetches Mathlib's precompiled dependencies.

```sh
lake build
lake env lean Certificates/Article.lean
lake env lean Certificates/PairedCheck.lean
lake env lean Certificates/DivisorOrbit.lean
lake env lean Certificates/Products.lean
lake env lean Certificates/Interval.lean
lake env lean Certificates/JointDepth.lean
lake env lean Certificates/JointAnalytic.lean
lake env lean Certificates/Windows.lean
lake env lean Certificates/PrimeMean.lean
lake env lean Certificates/Obstruction.lean
lake env lean Certificates/Composite.lean
lake env lean Certificates/Pointwise.lean
lake env lean Certificates/Listing.lean
lake env lean Certificates/Coordinate.lean
lake env lean Certificates/Exchange.lean
lake env lean Certificates/Powers.lean
lake env lean Certificates/Towers.lean
lake env lean Certificates/Transfers.lean
lake env lean Certificates/Flips.lean
python3 -B -m unittest -v
mkdir -p tmp/latex output/pdf
for paper in paired-primes divisor-cycles interval-sieve joint-depth \
             short-windows typical-primes type-I-mean obstruction allocations differences pointwise \
             listing characters composite-upper powers descent coordinate cubic exchanges towers tail \
             transfers mixed sparse spacing flips isolated ratios mixed-spacing; do
  latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
    -outdir=tmp/latex "article/$paper.tex" || exit 1
  cp "tmp/latex/$paper.pdf" output/pdf/
done
```

All drafts omit the byline. Set `\ArticleAuthor` near the top of the source to supply one. The article and Lean code were developed with AI assistance.

## Checks for the paired-primes paper

| Claim | Source and declaration |
| --- | --- |
| Reduction to all primes and scaling | [ErdosStraus.lean](../ErdosStraus.lean), `conjecture_iff_primes` and `scale` |
| Theorem 1, progression and infinitude | [PairedTheorem.lean](../ErdosStraus/PairedTheorem.lean), `paired_fractions_in_progression` and `infinitely_many_paired_primes` |
| Theorem 1, all positive multiples and products of eligible primes | [PairedProducts.lean](../ErdosStraus/PairedProducts.lean), `paired_on_multiples` and `paired_products_in_progression` |
| Lemma 3, all positive n and t, both directions | [DivisorSplit.lean](../ErdosStraus/DivisorSplit.lean), `two_multiples_iff_divisor_split` and `two_multiples_iff_split` |
| Split construction and complementary divisors | [Construction.lean](../ErdosStraus/Construction.lean), `split_values`, `split_hit_iff_small` and `no_split_at_one` |
| Formulas, Lemma 4 and cardinality | [Paired.lean](../ErdosStraus/Paired.lean), [PairedRanges.lean](../ErdosStraus/PairedRanges.lean) and [PairedCount.lean](../ErdosStraus/PairedCount.lean) |
| Reduced class and delay congruences | [PairedFamily.lean](../ErdosStraus/PairedFamily.lean), `paired_progression` |
| Equation (5), positive lower relative density for fixed B and K | [PairedDensity.lean](../ErdosStraus/PairedDensity.lean), `density_of_progression` and `positive_lower_density` |
| Theorem 2, finite variance and divergence of reciprocal sums | [FiniteVariance.lean](../ErdosStraus/FiniteVariance.lean), `Variance.rare_of_batches` and [ReciprocalAP.lean](../ErdosStraus/ReciprocalAP.lean), `large_reciprocal_block_ap` |
| Theorem 2, fixed B and K, including the pair requirement | [PrimePairs.lean](../ErdosStraus/PrimePairs.lean), `missing_pairs_rare` and [ExactDensity.lean](../ErdosStraus/ExactDensity.lean), `paired_density`, `paired_five_conditional`, `paired_five_density` and `pairs_in_every_class` |
| Corollary 5, all 6K + 3 denominators distinct | [Avoidance.lean](../ErdosStraus/Avoidance.lean), `avoid_denominators` and [IntegerDensity.lean](../ErdosStraus/IntegerDensity.lean), `integer_pairs_density` |
| Section 7, five exclusions with limiting proportions 7/12 and 7/2304 | [Five.lean](../ErdosStraus/Five.lean), `five_exclusions_iff`, `delayed_five_conditional` and `delayed_five_density` |
| Section 8, prime 68,041, first index 6 and twelve distinct denominators | [Article.lean](../Certificates/Article.lean), `prime`, `first_is_six` and `printed_pairs` |
| A billion misses and 500,000 disjoint pairs | [PairedCheck.lean](../Certificates/PairedCheck.lean), `billion_misses` |
| Printed tables, fraction sums, 105 surviving classes and a finite check of the divisor test | [test_article.py](../test_article.py) |

The certificates report axiom dependencies. The checked declarations use only `propext`, `Classical.choice` and `Quot.sound`. The second certificate specializes a general theorem without enumerating a billion indices. The integer proof starts with K + 3 disjoint pairs and discards at most one pair per early denominator. It records the common prime divisor and the original pairs explicitly.

### Optional kernel replay

The combined `leanchecker ErdosStraus` invocation crashed during import loading on the development Mac. Running the standard checker separately for each module succeeded. From the project root after the build, run the following in a POSIX shell. A separate call to the checker's single-module entry point checks the root without selecting every submodule again.

```sh
(
  set -e
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export LEAN_NUM_THREADS=1
  printf '%s\n' 'import LeanChecker' '#eval replayFromImports `ErdosStraus' | lean --stdin
  for file in ErdosStraus/*.lean; do
    name=$(basename "$file" .lean)
    leanchecker --verbose "ErdosStraus.$name"
  done
)
```

Replay uses Lean's own kernel with each module's imports loaded. It does not independently verify the whole of Mathlib.

## Prior work and scope

The paired formulas specialize [Dahan, Theorems 3.9 and 3.14 and Corollary 3.15](https://arxiv.org/pdf/2608.24035v2#page=15). The delay construction is related to [Dahan, Theorem 9.7(a)](https://arxiv.org/pdf/2611.08717#page=80). [Murakami](https://hexagonmath.org/pdf/2612.01937#page=2) studies the residue classes avoiding Type II witnesses. The modulus cutoff corresponding to our index bound B is 4B − 1. The [Lean equivalence](../ErdosStraus/SplitClasses.lean) makes the translation explicit.

The note combines those ingredients with an ordering argument that separates all 6K denominators and a density calculation for the simultaneous conditions. It makes no priority claim. A proof for every prime would imply the full conjecture. A single arithmetic progression leaves the other primes unresolved.
