# Exploring the Erdős–Straus conjecture

![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)
![Mathlib v4.36.0](https://img.shields.io/badge/Mathlib-v4.36.0-blue)
![Conjecture: open](https://img.shields.io/badge/conjecture-open-orange)
![License: Apache 2.0](https://img.shields.io/badge/license-Apache_2.0-green)

For every integer `n ≥ 2`, are there positive integers `x, y, z` with

```
4/n = 1/x + 1/y + 1/z ?
```

Erdős and Straus conjectured in 1948 that the answer is always yes. Nobody has proved it. This repository is a machine-checked study of what can be proved, which shortcuts fail, and where the open part of the problem sits.

```
4/17  = 1/5   + 1/34   + 1/170
4/409 = 1/104 + 1/6136 + 1/627406
```

## Status

This is an AI-assisted exploration, written with OpenAI Codex and Anthropic Claude under human direction. **It does not prove the conjecture.**

* **Machine-checked:** the Lean code in `ErdosStraus/`. It builds with `lake build`, contains no `sorry` and declares no axioms of its own.
* **Not reviewed by a mathematician:** the PDFs in `output/pdf/`, their LaTeX in `article/` and the notes in `research/`. Any argument there that is not backed by a linked Lean theorem is a working draft and may contain errors.
* **Novelty is not established.** Some results here may already be in the literature.

## Contents

- [What is in here](#what-is-in-here)
- [Results](#results)
- [A worked example](#a-worked-example)
- [Why the problem is hard](#why-the-problem-is-hard)
- [Getting started](#getting-started)
- [Repository layout](#repository-layout)
- [Open questions](#open-questions)
- [Background reading](#background-reading)
- [Contributing](#contributing)
- [License](#license)

## What is in here

| | |
|---|---|
| **Lean proofs** | 204 modules with about 1,880 theorems and lemmas, built on Mathlib |
| **Plain-language guides** | 20 notes in [`research/`](research/README.md), each with examples |
| **Draft papers** | 31 PDFs in [`output/pdf/`](output/pdf), indexed in [`article/README.md`](article/README.md) |
| **Search programs** | Python, C and C++ programs with 98 tests |
| **Full notebook** | [`NOTES.md`](NOTES.md), every result in the order it was developed |

## Results

Each row is a question we asked and the answer Lean checked. Most answers are negative: they show that a tempting route to a proof cannot work as stated. Every prime named below does have a solution.

| Question | Answer | Lean | Guide |
|---|---|---|---|
| What is left to prove? | Only primes in six residue classes modulo 840 remain. For each one it suffices to find a single index where either of two divisor tests succeeds. | [Adjacent](ErdosStraus/Adjacent.lean) | [products](research/products.md) |
| Is there a fixed number of attempts that always suffices? | No. For any B and K there are arbitrarily large primes where the first B attempts of a construction all fail, although at least K solutions exist. | [Delayed](ErdosStraus/Delayed.lean) | [index](research/README.md) |
| Solutions come in two types. Does one type tell us about the other? | No. For every K there is a list of K test values on which all 4^K patterns of "both types, one type, or neither" occur at infinitely many primes. | [MixedDensity](ErdosStraus/MixedDensity.lean) | [transfers](research/transfers.md) |
| Can we turn one solution into another by moving the prime between its factors? | Not in general. At p = 738,499,129 both types exist, and every such move fails at every solution. | [FlipExample](ErdosStraus/FlipExample.lean) | [flips](research/flips.md) |
| Must the two types share a product? | No. At p = 2,521 both types exist and no product works for both. | [MixedSeparate](ErdosStraus/MixedSeparate.lean) | [transfers](research/transfers.md) |
| Can a denominator be a polynomial in p? | Not a simple one. At p = 139,819,681 no denominator of any solution equals f(p)/E when E ≤ 11 and the three lowest coefficients of f are at most 11 in absolute value. Higher coefficients are unrestricted. | [Coordinate](Certificates/Coordinate.lean) | [coordinates](research/coordinates.md) |
| Can we reach a solution by exchanging two denominators at a time? | Not always. At p = 29,743,561 the moves reach 65 triples and none of them works. | [ExchangeExample](ErdosStraus/ExchangeExample.lean) | [exchanges](research/exchanges.md) |
| How many solutions do prime powers have? | For almost all primes p, there are K triples for every m/pⁿ with m ≤ M and every n ≥ 1. No denominator repeats, even after removing all factors of p. | [TowerDensity](ErdosStraus/TowerDensity.lean) | [towers](research/towers.md) |
| Which common divisors can a solution have? | For almost all primes p ≡ 1 modulo 4, every g in a fixed list is the gcd of a solution with two multiples of p. With one multiple of p, exactly the nonsquares modulo p occur. The case of one multiple of p was largely known; see below the table. | [GcdDensity](ErdosStraus/GcdDensity.lean) | |
| How many solutions can there be? | For every ε > 0, at most C(ε) n^ε √(n/m) sorted triples represent m/n. | [PointwisePower](ErdosStraus/PointwisePower.lean) | [pointwise](research/pointwise.md) |
| How rare are unsolved primes? | Their proportion among all primes tends to zero. This was already known. | [PrimePairs](ErdosStraus/PrimePairs.lean) | [paired](research/paired.md) |
| Is one simple test enough? | Unknown. It is a 2010 conjecture of Bello-Hernández, Benito and Fernández, who checked primes below 10¹⁴. Our search covers 10⁹ and Lean checks it below 100,000. Lean also proves it never passes a perfect square. | [Nested](ErdosStraus/Nested.lean), [NestedSign](ErdosStraus/NestedSign.lean) | [nested](research/nested.md) |

"Almost all primes" means the exceptions have relative density zero. That still allows infinitely many exceptions.

On common divisors: that the gcd of a solution with one multiple of p is a nonsquare modulo p follows in one line from Yamamoto's reciprocity condition (Mem. Fac. Sci. Kyushu Univ. Ser. A 19 (1965), 37–47, Lemma 4; see also [Bright and Loughran](https://arxiv.org/abs/1908.02526), Corollary 1.3 and Appendix A). [Kastoris](https://doi.org/10.5281/zenodo.24695011) (November 2026) states it for p ≡ 1 modulo 8 in Proposition 2.2, and Theorem 1.1 there proves a stronger, uniform converse for those primes. What this repository adds is a Lean proof, the case p ≡ 5 modulo 8, and the statement for solutions with two multiples of p. We claim no priority for the sign condition or for the converse when p ≡ 1 modulo 8.

## A worked example

The last row of the table uses a test that fits in one line. For an odd prime p, look for g ≥ 1 such that the least positive residue k of −p modulo 4g divides 4g+1.

Take p = 409 and g = 26. Then 4g = 104, and −409 leaves remainder 7 modulo 104. Since 7 divides 105, the test succeeds. Put

```
h = (4g+1)/k = 15      a = (p+k)/(4g) = 4      c = ha − 1 = 59
```

and read off the triple `(ga, gac, pgc)`:

```
4/409 = 1/104 + 1/6136 + 1/627406
```

[Lean proves](ErdosStraus/Nested.lean) that a success always gives a solution, and exactly which solutions arise this way. The family goes back to Bello-Hernández, Benito and Fernández ([arXiv:1010.2035](https://arxiv.org/abs/1010.2035)). Whether every odd prime passes for some g is open.

## Why the problem is hard

Polynomial identities settle most residue classes. Mordell's identities leave only the primes congruent to 1, 121, 169, 289, 361 or 529 modulo 840. All six are squares, and a known obstruction rules out any polynomial identity valid throughout a square class.

Every other method studied here is a test of the form "some number near p has a divisor in a given residue class". Each test succeeds for most primes. For a prime congruent to 1 modulo a large factorial, every test with a small modulus fails, and success depends on how one specific number factors. Nothing known forces that.

The results above measure this gap from several sides. None of them closes it.

## Getting started

You need [elan](https://github.com/leanprover/elan) for Lean and Python 3. The Lean and Mathlib versions are pinned. Python uses only the standard library.

```sh
git clone https://github.com/Nano-AI/erdos-straus.git
cd erdos-straus
lake exe cache get      # download prebuilt Mathlib
lake build              # check every Lean proof
python3 -m unittest     # run the 98 tests
```

Find a solution for one n and have Lean check it:

```sh
python3 search.py 1129
python3 search.py 1201 --lean | lake env lean --stdin
```

Print the axioms a headline theorem depends on:

```sh
lake env lean Certificates/Towers.lean
```

Rerun the search behind the last row of the results table:

```sh
cc -O2 -pthread -o cubic_search cubic_search.c -lm
./cubic_search depth 100000000
```

## Repository layout

| Path | Contents |
|---|---|
| [`ErdosStraus.lean`](ErdosStraus.lean) | The conjecture as a Lean proposition and the basic reductions |
| [`ErdosStraus/`](ErdosStraus) | All Lean proofs |
| [`Certificates/`](Certificates) | Files that replay headline theorems and print their axioms |
| [`research/`](research/README.md) | Plain-language guides and the Python behind their examples |
| [`article/`](article/README.md) | LaTeX sources and rebuild instructions for the draft papers |
| [`output/pdf/`](output/pdf) | The built PDFs |
| `*.py`, `*.c`, `*.cpp` | Search programs |
| `test_*.py` | Tests that compare the programs with independent searches |
| [`surface.html`](surface.html), [`taylor.html`](taylor.html) | Interactive pictures of the solution surface |
| [`NOTES.md`](NOTES.md) | The full research notebook |

## Open questions

* **The conjecture.** Force a solution for every prime in the six remaining classes.
* **The one-line test.** Does every odd prime pass the test in [the worked example](#a-worked-example)? This is the conjecture of Bello-Hernández, Benito and Fernández, and it is stronger than Erdős–Straus.
* **Prior work.** Several results here have not been checked against the literature. Pointers are welcome.
* **Review.** The analytic arguments in the draft papers need a human reader.

## Background reading

1. [Bloom and Elsholtz, Egyptian fractions](https://www.math.tugraz.at/~elsholtz/WWW/papers/bloom-elsholtz-naw5-2022-23-4-237.pdf). An introduction in English.
2. [Erdős, 1950](https://users.renyi.hu/~p_erdos/1950-02.pdf#page=4). The original statement, in Hungarian.
3. [Elsholtz and Tao, Counting the number of solutions to the Erdős–Straus equation on unit fractions](https://arxiv.org/abs/1107.1010). The two types of solution and the formulation used here, which allows repeated denominators.
4. [Mihnea and Dumitru](https://arxiv.org/abs/2509.00128). A reported verification through 10¹⁸. It was not rerun here.
5. [Bello-Hernández, Benito and Fernández, On Egyptian fractions](https://arxiv.org/abs/1010.2035). The source of the one-line test in the worked example, its square obstruction and the conjecture that every prime 1 modulo 4 passes.

[`NOTES.md`](NOTES.md#reading-order) has the longer list.

## Contributing

Issues and pull requests are welcome, especially corrections to the drafts and references to earlier work.

For Lean changes, `lake build` must pass with no `sorry` and no new axioms. For changes to the programs, run `python3 -m unittest`.

## License

[Apache 2.0](LICENSE).

## Acknowledgments

Built on [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4). Written with OpenAI Codex and Anthropic Claude.
