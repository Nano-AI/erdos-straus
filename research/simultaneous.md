# Can a fixed number of rounds ever suffice?

**Conditional result.** Assume [Dickson's conjecture on linear forms](https://mathworld.wolfram.com/DicksonsConjecture.html). Choose any fixed number B of rounds. There are arbitrarily large primes p equal to 1 modulo 840 for which **all seven searches miss through B**, yet a later scaled denominator gives a solution to Erdős–Straus.

The seven searches are the union of [the older four](../ErdosStraus/Depth.lean) and [the five in the shorter search](windows.md). The two lists share the first and last denominator tests. A round fixes each search's own index j. It can involve many divisor checks.

[Simultaneous.lean](../ErdosStraus/Simultaneous.lean) proves three separate statements.

* `simultaneous_miss` is unconditional. It gives a sufficient criterion for misses at a particular prime.
* `unbounded_combined_misses` assumes simultaneous primality for the forms `i n + 1` for every finite initial interval of positive i. It gives arbitrary runs of misses.
* `solvable_after_combined_misses` assumes the progression version below. It also supplies a later solution. The assumption is an explicit parameter of the theorem.

These statements concern fixed bounds. They allow a stopping rule that grows with p. The theorem about [delayed solutions for the t search alone](README.md#many-solutions-can-all-escape-the-first-b-construction-attempts) is unconditional.

## Why the searches can fail together

Call an integer positive in sign if it is a nonzero square modulo p, and negative in sign if it is a quadratic nonresidue. These signs multiply. Take a prime `p ≡ 1 mod 4` with `p > 4B`. Suppose

1. Every integer from 1 through `4B+1` has positive sign.
2. For each positive s and b with `s+b ≤ 4B+1`, the quotient `(sp+b)/(s+b)` is an integer prime w.

Every prime factor of `sp+b` then has positive sign. The factors of `s+b` are small. The remaining prime w must have positive sign too, since `sp+b ≡ b mod p` and both b and `s+b` have positive sign.

For `1 ≤ j ≤ B`, the [earlier sign argument](contradiction.md) says that the first denominator, last denominator and multiplier searches require a negative prime factor in the respective numbers

```
p + (4j−1)          (4j−1)p + 1          4jp + 1.
```

All three numbers have the form above. The pair and scaled denominator searches would require a negative sign on j or on `4j−1`, also impossible.

For a product hit, `4ucd = p+a` and a divides `pu+c`. The [product sign lemma](../ErdosStraus/TypeIWindow.lean) gives d negative sign. This rules out `j = cd` because d would be small. For `j = uc`, the congruence `a ≡ 4jd mod p` gives a negative sign. Yet a divides `pu+c`, all of whose prime factors have positive sign since `u+c ≤ 2B`. This rules out the last search.

## The unproved step

Let `M = 4B+840`, `L = 4 × M!`, `R = ML`, and `p = Ln+1`. The choice of L makes p equal to 1 modulo 840 and modulo `4i` for every small i. Quadratic reciprocity therefore supplies condition 1 whenever p is prime. For condition 2 observe that

```
(sp+b)/(s+b) = 1 + i n,     i = sL/(s+b).
```

Here i is a positive integer at most R. The list `1 + i n` for `1 ≤ i ≤ R` includes p itself. All its members are 1 at n = 0, so no prime divides their product for every n. Dickson's conjecture predicts that they are simultaneously prime for arbitrarily large n. This is a sufficient hypothesis. The proof does not show it is necessary.

## Forcing an actual solution later

Put `D = 4L+1`. Choose a prime `Q = 4Le−1 > RD+D` using Dirichlet's theorem on primes in progressions. Impose the extra condition `Ln ≡ −D mod Q`, possible because L is invertible modulo Q. This forces

```
Q divides p + 4L,     t = Le,     d = L,     m = Le².
```

Since `Q = 4t−1` and `dm = t²`, this is an actual [scaled denominator solution](construction.md). The earlier misses imply `t > B`.

Why can we still invoke Dickson's conjecture? At Q a zero of `i n + 1` in the chosen progression would imply `Q | iD−L`, impossible because `0 < iD−L < Q`. At any other prime we can take n equal to zero modulo that prime while satisfying the progression modulo Q, by the Chinese remainder theorem. Writing `n = r+Qk` therefore gives a finite family of admissible linear forms in k. The precise special case is `PrimeRaysInProgressions` in Lean.

The factorial serves to make all divisions exact. This argument gives no practical prediction of the size of the first prime that needs a given number of rounds.
