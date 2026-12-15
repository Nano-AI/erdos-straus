# Counting all sorted solutions in an interval

[Paper](../output/pdf/interval-sieve.pdf) · [LaTeX](../article/interval-sieve.tex) · [Lean proof](../ErdosStraus/Interval.lean) · [Implementation](../interval_sieve.cpp) · [Tests](../test_interval.py)

For each prime p congruent to 1 modulo 4 in (N, 2N], we want the complete list of solutions in increasing order. The list is allowed to be empty. If one of these primes had an empty list, it would disprove the conjecture. The primes outside this class already have elementary representations.

## Example

At p = 13 the four solutions split into two types. The largest denominator is always a multiple of 13. The middle denominator distinguishes the types.

| x | y | z | Denominators divisible by 13 | s |
| ---: | ---: | ---: | --- | ---: |
| 4 | 20 | 130 | z | 2 |
| 4 | 18 | 468 | z | 4 |
| 5 | 10 | 130 | z | 5 |
| 4 | 26 | 52 | y and z | 2 |

A count of successful values of s would give 3. A count of first denominators would give 2. Recording the full parameters gives 4, with no duplicates.

## How to count

For **Type I**, let s = MD with M squarefree, put d = sD, and form H = 4d+1. This chooses the least positive s with d dividing s². For each divisor w of H with w ≤ 2s and w congruent to 3 modulo 4, test two progressions at primes p > 2s.

* The direct progression requires 4s to divide p+w. It uses q = w.
* The inverse progression requires 4s to divide pw+1 and 2sw < H < pw. It uses q = H/w. The first strict inequality prevents a second count when both divisors are small. The second enforces q < p.

The first denominator is x = (p+q)/4. With k = (x+pd)/q the others are y = xk/d and z = pk. Every admissible d determines just one q at fixed p. The [descent argument](../ErdosStraus/NoSwap.lean) is what makes d alone sufficient.

For **Type II**, let s = abc, with a and b coprime, and set e = a²c, f = b²c and R = 4s−1. Require p > 2s, R dividing p+4e, and Rs < pf+s. Then

```
x = (ps+e)/R        y = ps        z = p(pf+s)/R
```

The inequality puts y before z. The ratio e/s in lowest terms recovers a/b, so the parameters are unique even when several triples share s and p.

## Why the interval matters

A single row works for all primes in its progressions. Both searches need only s ≤ N because 2s < p ≤ 2N. For the Type I list, scanning every possible small divisor separately for each row would be expensive. Instead we group the row values H and use product and remainder trees. At a node where all rows are divisible by w and a prime r does not divide w, wr divides the product exactly when it divides at least one row. This lets us discard whole groups. Repeated primes need their own test. Sorting by s ensures each candidate crosses at most one size boundary per level of a tree.

The algorithm starts from primes congruent to 3 modulo 4. From a match it can add a prime congruent to 1 modulo 4 or a pair of primes congruent to 3 modulo 4, with repetition. These steps generate exactly the desired divisors. Different generation paths are merged before marking.

The [paper](../output/pdf/interval-sieve.pdf) proves a deterministic bound of N times a fixed power of log N in the bit model. It uses [Elsholtz and Tao, Proposition 1.4](https://arxiv.org/pdf/1107.1010#page=5) to bound the combined size of the lists and [Bernstein's product and remainder trees](https://swc-math.github.io/aws/2006/06BernsteinNotes.pdf#page=29) to search them. [Dahan, Section 7](https://arxiv.org/pdf/2608.24035#page=45) asks for a quasi-linear Type I pass without integer factorization. The selective method does not require complete factorizations of the rows, but it does identify some prime divisors in batches. Bernstein calls this batch factorization. We leave the stronger interpretation of that question open.

## Scope of the verification

* [BatchTree.lean](../ErdosStraus/BatchTree.lean) proves the node test, equality of the traversal with direct filtering, and completeness of the divisor generation rules.
* [IntervalProduct.lean](../ErdosStraus/IntervalProduct.lean) and [IntervalSplit.lean](../ErdosStraus/IntervalSplit.lean) give bijections for the two types.
* [Interval.lean](../ErdosStraus/Interval.lean) combines them in `Batch.intervalEquiv`. The target allows repeated denominators. Lean proves strict order for these primes. The equivalence `Batch.conjecture_iff_intervals` isolates the unresolved nonemptiness statement.
* [Certificates/Interval.lean](../Certificates/Interval.lean) reports the axioms used. The complexity proof, the generation schedule and the C++ implementation are outside the formal verification.

## Reproduce

From the project root, use a C++17 compiler with 128-bit unsigned integers, a 64-bit unsigned long and GMP with its C++ bindings. On an Apple Silicon Mac with Homebrew GMP, also pass `-isystem /opt/homebrew/include -L/opt/homebrew/lib`.

```sh
mkdir -p tmp
c++ -O3 -std=c++17 interval_sieve.cpp -lgmpxx -lgmp -o tmp/interval_sieve
tmp/interval_sieve 8 --triples
tmp/interval_sieve 2048 --matches
tmp/interval_sieve 4096 --counts
for n in 4096 16384 65536; do tmp/interval_sieve "$n"; done
python3 -B -m unittest -v test_interval
lake build ErdosStraus.Interval
lake env lean Certificates/Interval.lean
```

The default output counts eligible primes, rows, small matches, triples of each type and unmarked primes. Each unmarked prime is printed to standard error. The CSV modes list individual triples, small divisor matches or counts by prime, including zeros. The accepted range 1 ≤ N < 2³⁰ protects the integer arithmetic. Available memory can impose a much smaller limit. The program stores all rows. It splits the largest product trees into blocks to respect GMP's size limits.

The tests compile a temporary binary when GMP is available. They compare all 2,168 triples for eligible primes through 1,024 with a direct scan of x and y, compare other intervals with a divisor search at fixed x, and check all 14,700 small matches at N = 2,048 against individual divisibility tests.
