# Constructing a solution from two remainders

**Result.** Fix one denominator at `p t`. Two small remainders suffice to find every split described below, without factoring any large number. The construction gives a solution for each of the 30 late primes in the saved scan. For any fixed upper limit on t, arbitrarily large primes in the class 1 modulo 840 defeat that limit. Both the construction and the fixed-limit obstruction are proved in [Construction.lean](../ErdosStraus/Construction.lean).

Here t is the quotient of a denominator by p. It is a different index from j in the project's four-route search.

## The rule

For positive p and t set `q = 4t−1`. Look for positive d and m with

```
d m = t²,       q divides p+4d.
```

Since `16t² ≡ 1 mod q`, the second test is equivalent to `q divides 4pm+1`. Multiply the first divisibility condition by 4m for the forward implication, and the second by 4d for the reverse. Since `d m = t²`, at least one of d and m is at most t. Also t is the inverse of 4 modulo q. This leaves just two possible small factors.

1. Try the least nonnegative remainder of `−tp` modulo q as d.
2. Try the least nonnegative remainder of `−t p⁻¹` modulo q as m.

Retain a candidate if it lies between 1 and t and divides t². Recover the other factor by division. If p and q have a common prime factor, skip t since `q | 4pm+1` is impossible. The equivalence for small factors is `split_hit_iff_small` in Lean.

For a successful split use

```
x = (pt+d)/q,     Z = (pm+t)/q,     y = pt,     z = pZ.
```

Both quotients are integers. Multiply `p+4d` by t and m respectively and subtract qd and qt. The identity `d Z = t x` follows by cross multiplication. Therefore

```
(4t−1)x Z = pt Z + d Z = pt Z + t x,
```

which gives `4/p = 1/x + 1/y + 1/z`. This is `split_hit_solvable`. The theorem allows reordering. When `p > 4t²`, the displayed triple already has `x < y < z` since `d ≤ t²`, `q ≥ 3` and `pm+t > qt`.

This reuses the Type II residue family in [Elsholtz and Tao, Proposition 1.9, p. 8](https://arxiv.org/pdf/1107.1010#page=9). Indeed write d as `a²D` with D squarefree. From `d | t²` one gets `aD | t`, so `4aD | q+1`. The remainders here select a divisor from that family.

## The twelve-round example

Take `p = 51,586,428,721`. At `t = 42`, we have `q = 167`. The first remainder gives `d = 9`, which divides `42² = 1,764`. Thus `m = 196`, and

```
4/51586428721 = 1/12973832373 + 1/2166630006282 + 1/3123277168423844996354.
```

The same d and t work throughout `p ≡ −36 mod 167`. Intersecting with the example's class `p ≡ 121 mod 840` gives an infinite prime family by the Chinese remainder theorem and [Dirichlet's theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf#page=1). The two residues are coprime to their respective moduli and those moduli are coprime. The example's eleven early failures need not persist across that family.

## Why no fixed t limit works

If `p ≡ 1 mod 4t−1`, both remainders are `3t−1`, which exceeds t. That t cannot work. Lean proves this as `no_split_at_one`. Given any bound B and any size threshold N, pick a prime p above N congruent to 1 modulo `(4B+840)!`. Every t from 1 through B fails, and `p ≡ 1 mod 840`. Lean verifies the prime existence and the whole conclusion as `arbitrarily_long_split_misses`.

We can even **prescribe the first successful t** for arbitrarily large choices of T. Choose `Q = 4T−1` prime with `Q ≥ 11`. There are infinitely many such Q by Dirichlet's theorem applied to 3 modulo 4. Set `M = lcm(1,2,…,Q−1)`. Choose primes p satisfying

```
p ≡ 1  mod M
p ≡ −1 mod Q.
```

The Chinese remainder theorem and Dirichlet's theorem give infinitely many such primes for every chosen Q. M is a multiple of 840. All earlier t fail by the obstruction, but `d = m = T` works at T because `p+4T = p+1+Q`. Lean proves the implication from these congruences as `first_split_of_congruences`. The existence argument using the two congruences is on paper. A small example is `T = 3`, `Q = 11`, `M = 2520`, `p = 78121`.

### Consequence for growth

For some constant c > 0, infinitely many primes in these classes have first successful `t ≥ c log p`. To see this, take the least such p for each Q. [Linnik's theorem](https://arxiv.org/abs/0906.2749) gives `p ≤ C (M Q)^L` with absolute constants C and L. Also `log(M Q) = O(Q)`, as follows by an elementary estimate.

Write `D(n) = lcm(1,…,n)`. The ratio `D(2n)/D(n)` divides the central binomial coefficient `binom(2n,n)`. Indeed each prime contributes at most one additional power to D over this interval. Whenever a prime power lies in `(n,2n]`, its contribution to the exponent of that prime in the binomial coefficient is one by counting its multiples in the factorials. The contributions from all other powers are nonnegative. Hence `D(2n) ≤ 2^(2n) D(n)`. Iterating up to the next power of two gives `log D(Q) = O(Q)`, and `D(Q) = M Q`. Thus `log p = O(T)`. Distinct T give distinct primes because each has a unique first successful t.

This argument alone rules out every bound growing strictly more slowly than log p for this construction. It gives no lower bound on the number of four-route rounds.

### What the generalized Riemann hypothesis adds

[Murakami's December 2026 preprint, equation (1) and Theorem 1](https://hexagonmath.org/pdf/2612.00878v1#page=1), uses a modulus R. It asks for positive integers a and c with `ac | (R+1)/4`, `R | pc+a` and `R ≡ 3 mod 4`. The paper calls the second factor t. Here we call it c because t already indexes the scaled denominator.

[SplitClasses.lean](../ErdosStraus/SplitClasses.lean) proves that this criterion at `R = 4t−1` is exactly our split test at t. In particular, `bounded_witness_iff_split` gives the exact conversion for every integer cutoff B. There is a witness with `R ≤ B` if and only if there is a successful split for some positive `t ≤ floor((B+1)/4)`.

The preprint assumes the generalized Riemann hypothesis for Dirichlet L-functions. Fix any `0 < α < 1/4`. For every sufficiently large X it reports primes `X/2 < p ≤ X` in the class 1 modulo 840 with no witness through `B = floor(exp((log X)^α))`. This rules out a universal cutoff of `C (log p)^k` for this one search under the preprint's hypotheses, for any fixed positive C and k. Indeed, `(log X)^α` eventually exceeds `log(4C) + k log log X`, so the converted cutoff eventually exceeds that proposed limit. Other searches can still find a solution early for those same primes.

The [Lean community's RH project](https://github.com/leanprover-community/riemann-hypothesis) includes the Dirichlet result. Our local Lean check covers the exact conversion between definitions. We have not imported or rebuilt either external proof.

## Reproduce and interpret the checks

```sh
lake build ErdosStraus.Construction
python3 -B research/construction.py
```

[The script](construction.py) tests the two remainders against complete divisor lists for every t from 1 through 50 and a full set of p remainders at each t. It checks three prescribed first hits and reconstructs a triple for all 30 late cases from [the scan](../three_routes_1e11.txt). The largest first t there was 90 at p = 37,662,465,481. Every triple passed exact integer cross multiplication. This is a selected sample.

**The missing statement** is a guarantee that, for every remaining prime, at least one t gives a small remainder dividing t², or another construction succeeds when all of these tests fail. The fixed-limit obstruction permits solutions at larger t as well as solutions with only one denominator divisible by p.
