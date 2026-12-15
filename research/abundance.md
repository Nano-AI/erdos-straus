# Many solutions with no shared denominators

**Claim on paper.** For sufficiently large integers X, put

```
L = floor((log₂ X)^(1/4)),     m = floor(L³/2^24),
T = floor((2^L+1)/4).
```

Among primes X/2 < p ≤ X, at most `2X · 2^(−3m) + √X` fail to have at least m Type II solutions with distinct indices t ≤ T and all 3m denominators different. In particular the number guaranteed is of order (log X)^(3/4), with at most `O(X exp(−c (log X)^(3/4)))` exceptions for some absolute c > 0. This upper bound still grows without limit. It cannot eliminate the last possible exception.

The argument uses the intermediate sieve estimates in [Trybushnyi v2](https://arxiv.org/pdf/2611.14167v2). The paper's main theorem alone bounds the number of inputs with zero solutions. To count many solutions we group congruences by their index **before** estimating the number of inputs missing large groups. Lean checks the finite counting lemma and the separation of denominators here. The application of the external estimates and the asymptotic deductions are paper arguments.

## 1. Separate the solutions

For each successful [split](construction.md) choose one factorization dₜ mₜ = t² with (4t−1) dividing p+4dₜ. The solution is (xₜ, pt, pZₜ), where

```
(4t−1)xₜ = pt + dₜ,        (4t−1)Zₜ = p mₜ + t.
```

For t ≤ T and p > 4T³, all solutions lie in the ranges xₜ < p ≤ pt ≤ pT < pZₜ. This follows from dₜ ≤ T² and mₜ ≥ 1. The middle terms plainly distinguish the indices. If Zₜ = Zₛ, reducing the second equation modulo p gives (4s−1)t ≡ (4t−1)s, hence t = s since both are below p. Finally, for t < s,

```
(4s−1)(4t−1)(xₜ−xₛ) = p(s−t) + (4s−1)dₜ − (4t−1)dₛ > 0
```

because (4t−1)dₛ ≤ 4s³ < p. Thus every new index contributes three fresh denominators. See [Separation.lean](../ErdosStraus/Separation.lean), especially `split_disjoint`. With the chosen L we have 4T³ < X/2 for sufficiently large X.

## 2. Group the events by index

Use numerator K = 4 and the parameters of [§4](https://arxiv.org/pdf/2611.14167v2#page=10), in particular ℓ = floor(log₂ L)+1 and P₀ the product of the odd primes ≤ 2^ℓ. Take X sufficiently large that L ≥ 2^23. We have P₀ ≤ 2^(4L) by §8, and every prime in our interval is coprime to P₀.

Fix a unit class 0 ≤ r < P₀. On the progression p = r + P₀ j, [Proposition 7.1](https://arxiv.org/pdf/2611.14167v2#page=21) provides a family D* of triples (a,c,d) of positive integers. Write

```
t = acd,     u = 4t−1 ≤ 2^L,     v = u/gcd(u,P₀).
```

An event is the condition u | pc+a, equivalent by Lemma 4.3 to one residue class of j modulo v. Its weight is 1/v. By [the split equivalence](../ErdosStraus/SplitClasses.lean) a hit supplies a successful t. The total weight is at least L³/2^20 ≥ 16m. Every subfamily inherits the absence of duplicates and nested pairs required in [Proposition A.5](https://arxiv.org/pdf/2611.14167v2#page=25).

Keep all events with the same u together. They have the same v. By Proposition A.5, the map from triples to events is injective, and condition (E5) says that equal moduli and a common point would force equal events. Thus the residues in a group are distinct and its weight is at most 1. Greedily accumulate whole groups until their total first reaches 4, then start another block. Each completed block has weight between 4 and 5. There is enough weight to form 2m disjoint blocks. Discard the unused groups. Each retained index t occurs in exactly one block.

## 3. Bound the inputs that miss many blocks

Take any union of at least m of these blocks. Its mass µ satisfies 4m ≤ µ ≤ 10m. With k = 121m we have µ ≤ 2^(3ℓ) and 2k ≤ 2^(3ℓ+6). Thus [Proposition 6.5](https://arxiv.org/pdf/2611.14167v2#page=20) applies to this subfamily and gives

```
ln Z(−1,−1) ≤ −0.995µ,      ln Z(2,2) ≤ 8.001µ.
```

Use A = 5m and B = 116m in [Proposition 2.5](https://arxiv.org/pdf/2611.14167v2#page=8). Its three inequalities hold because 5 ln 2 < 3.98, 116 ln 2 > 80.01 and A+B = k. Write N′ = floor(X/P₀). The count of j in [0,N′] avoiding the entire union is at most

```
2N′ · 2^(−5m) + (2^L (L+1)²)^(242m).
```

Here the number of events plus one is at most 2^L (L+1)² by the summation in the proof of Proposition 8.1. The estimate counts all j, which also bounds the desired subset producing primes.

Fewer than m different successful indices means fewer than m occupied blocks. Hence at least m blocks are missed. There are at most 2^(2m) choices for such a union. The union bound is [SieveBlocks.lean](../ErdosStraus/SieveBlocks.lean), `few_hits_of_avoidance`, with each retained index colored by its block and the integer part of the displayed bound as U. This step uses no independence assumption.

Summing over at most P₀ unit classes gives the first term 2X · 2^(−3m). The base-two logarithm of the remaining error is at most

```
4L + 2m + 242m(L + 2 log₂(L+1))
    ≤ (242/2^24 + o(1)) log₂ X < (log₂ X)/2.
```

This proves the stated bound. The disjointness comes from step 1.

## 4. What happens after a long initial failure?

Assume Dirichlet GRH as in [Murakami, Theorem 1](https://hexagonmath.org/pdf/2612.00878v1#page=1). Take α = 1/8 and H = floor(exp((ln X)^(1/8))). For sufficiently large X there are at least

```
X exp(−C (ln X)^(5/8))
```

primes in (X/2,X] congruent to 1 modulo 840 with no Type II witness modulus through H. Indeed the paper gives an exponent (4+ε)/8 ≤ 5/8. By [bounded_witness_iff_split](../ErdosStraus/SplitClasses.lean) this is exactly failure at every t through floor((H+1)/4).

Divide the exception bound above by this lower bound. The ratio tends to zero since 3/4 > 5/8. Thus, conditional on that input, even **within this set of primes with long initial failures**, the proportion with at least m disjoint solutions at later indices through T tends to one. This says nothing about any one prescribed member. The unconditional [paired construction](paired.md) gives a different way to select primes with many late successes.
