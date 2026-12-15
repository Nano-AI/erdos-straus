# Delayed Type II solutions and disjoint pairs in the Erdős–Straus equation

[Read the four-page PDF](../output/pdf/paired-primes.pdf) · [Typst source](paired-primes.typ) · [Lean theorem](../ErdosStraus/PairedTheorem.lean)

This working draft treats one family of primes. For fixed positive B and K, the theorem constructs a reduced residue class in which every sufficiently large prime has K pairs of solutions using 6K distinct denominators. Whenever two denominators in any solution are multiples of p, both exceed Bp. A solution with just one multiple of p could appear early in another search.

## Reproduce the article

Run these commands from the project root. The toolchain and Mathlib are pinned to v4.36.0. On a fresh checkout, `lake exe cache get` can fetch Mathlib's precompiled dependencies.

```sh
lake build ErdosStraus.PairedTheorem ErdosStraus.TypeIIWindow
lake env lean Certificates/Article.lean
lake env lean Certificates/PairedCheck.lean
typst compile article/paired-primes.typ output/pdf/paired-primes.pdf
```

The PDF was built with Typst 0.15.1. The working draft has no byline. To supply one, pass `--input author="Name"` to `typst compile`. The article and Lean code were developed with AI assistance.

## What Lean checks

| Article | Source and declaration |
| --- | --- |
| Theorem 1, progression and infinitude | [PairedTheorem.lean](../ErdosStraus/PairedTheorem.lean), `paired_fractions_in_progression` and `infinitely_many_paired_primes` |
| Lemma 2, including unordered or repeated multiples | [PairedTheorem.lean](../ErdosStraus/PairedTheorem.lean), `split_of_two_multiples`, and [Construction.lean](../ErdosStraus/Construction.lean), `no_split_at_one` |
| Two formulas, separation and cardinality | [Paired.lean](../ErdosStraus/Paired.lean), [PairedRanges.lean](../ErdosStraus/PairedRanges.lean) and [PairedCount.lean](../ErdosStraus/PairedCount.lean) |
| Construction of a reduced class | [PairedFamily.lean](../ErdosStraus/PairedFamily.lean), `paired_progression` |
| Prime 68,041 and twelve distinct denominators | [Article.lean](../Certificates/Article.lean), `prime`, `no_early_multiple` and `printed_pairs` |
| A billion misses and 500,000 disjoint pairs | [PairedCheck.lean](../Certificates/PairedCheck.lean), `billion_misses` |

The certificates report axiom dependencies. The checked declarations use only `propext`, `Classical.choice` and `Quot.sound`. The second certificate derives its conclusion from the general result. It does not enumerate a billion indices.

The density observation in §5 uses the prime number theorem for a fixed arithmetic progression and is outside the Lean formalization. The article makes no priority claim and leaves the full conjecture open.
