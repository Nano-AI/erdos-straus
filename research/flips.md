# How far can we get by moving the prime?

[Article](../output/pdf/flips.pdf) · [All five alternatives in Lean](../ErdosStraus/FlipAll.lean) · [Checked examples](../ErdosStraus/FlipExample.lean) · [Exact search](flips.py)

At p = 738,499,129 the two rows below both solve `4/p = 1/x + 1/y + 1/z`.

| Multiples of p | x | y | z |
| --- | ---: | ---: | ---: |
| One | 192,481,156 | 4,523,307,166 | 954,416,686,368,702,404 |
| Two | 184,624,785 | 13,141,710,160,415,640 | 218,152,388,662,899,624 |

Yet **every solution at this prime is isolated** in the following precise sense. Keep the three factors a,b,c described below. Change which of the denominators carry p, and allow a new scale. Each of the five other choices fails even the weaker test of integrality. This holds for every positive choice of labels, including ones with common factors.

This answers a question about a possible proof strategy. Erdős–Straus asks for just one solution. The obstruction would be vacuous at a prime with no solutions, which is why the two explicit rows matter.

## Recovering the factors

Consider primes p ≡ 1 modulo 4. Divide each multiple of p in a solution by p, then divide the resulting entries by their common gcd. The three entries have the form bc,ac,ab with pairwise coprime labels a,b,c. [The normalization proof](../ErdosStraus/PlacementEquation.lean) recovers the original entries and the equation.

Choose coefficients A,B,C from 1,p using both values. Compute

```
G = (Aa + Bb + Cc)/(abc)
(x,y,z) = (G/4) (pbc/A, pac/B, pab/C).
```

We call a choice a **target** when G is a multiple of four. A target gives a solution immediately. We call it **integral** when G is an integer. For example the second row above uses (a,b,c) = (8,5,83), (A,B,C) = (p,1,1) and G/4 = 444,879.

At any target with coefficients (A,B,B), the gcd of b,c divides a. Dividing all three labels by this gcd multiplies every G by its square. Thus any second integral choice would still be integral after normalization. [Lean verifies this reduction](../ErdosStraus/FlipAll.lean) for arbitrary positive labels.

## One divisor test for all five alternatives

After permuting labels, a single change between the two types uses (p,1,1) and (p,1,p). Put s = (pa+b)/c. The two quotients are

```
G₂ = (s+1)/(ab)        G₁ = (s+p)/(ab).
```

They are both integral, with at least one a target, precisely when s divides pa+b, ab divides p−1 and at least one of s+1,s+p is divisible by 4ab. We call the stronger case where both are targets a **flip**. It requires 4ab to divide p−1.

Why do single changes suffice for the existence question about alternatives?

* Moving the distinguished coefficient to a different label without changing type would force ab to divide p−1 after relabelling. A single change would then also work.
* Complementing all coefficients is possible somewhere exactly when p+1 has a divisor s equal to 3 modulo 4. This gives a single change at a = b = 1. It need not be at the original target.

These arguments and the converse give [the exact criterion](../ErdosStraus/FlipRigid.lean). If the search over single changes is empty, all five alternatives fail at every target.

## Why the finite exclusion is complete

[The two sharp bounds](../Certificates/Flips.lean) use different d.

| Requirement | d | Necessary bound |
| --- | --- | --- |
| Both targets | (p−1)/(4ab) | 16ab ≤ (d+2)(d+6) |
| One target, one integral | (p−1)/(ab) | 3ab ≤ (d+4)(d+5) |

[The first proof](../ErdosStraus/FlipSharp.lean) covers any positive common modulus m in place of 4, with bound m²ab ≤ (d+2)(d+2+m) for d = (p−1)/(mab). The second bound uses [a square modulo 4](../ErdosStraus/FlipTarget.lean). [Equality](../ErdosStraus/FlipTargetSharp.lean) in the second row forces 3a = b+1, s+1 = ab, d+4 = b and b ≡ 11 modulo 12. [Every such b works](../ErdosStraus/FlipBoundary.lean), though the resulting input can be composite. The prime 64,901 realizes equality at b = 59.

For p = 738,499,129 we have p−1 = 24 × 30,770,797. The large factor is prime. If it divided ab, then d ≤ 24, contradicting the bound. Even the weaker inequality ab ≤ (d+2)(d+3) for two integral quotients suffices. Thus ab divides 24. Just **21 ordered coprime pairs** remain. [The certificate](../ErdosStraus/FlipData.lean) verifies the factorizations of pa+b and checks every divisor at each pair. It also treats p = 317,209, where no flip exists but integral alternatives do.

## Scope and reproduction

[The article](../output/pdf/flips.pdf) also gives a mean estimate and conditional infinite constructions assuming Dickson's conjecture. [A separate sieve argument](../output/pdf/isolated.pdf) gives infinitely many primes with a bounded number of nonisolated targets. The analytic arguments are on paper. It remains open here whether the count vanishes at infinitely many primes.

```sh
python3 -B -m research.flips 17 64901 317209 738499129 --list
python3 -B -m unittest -v test_flips
lake build ErdosStraus.FlipExample ErdosStraus.FlipBoundary
lake env lean Certificates/Flips.lean
uv run --with sympy python -B -m research.flip_certificate | cmp - ErdosStraus/FlipData.lean
```

The generator only proposes proof data. Lean checks the primality, the list of eligible pairs, the coverage of divisors including repeated factors, and the exclusions. The Python tests independently start with sorted triples from the fraction equation for primes below 700 and test all six coefficient choices. The ordered pairs counted by the script are candidate pairs before factoring pa+b. Distinct records can contribute the same target.
