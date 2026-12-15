# Forcing a solution at one first denominator

[Companion paper](../output/pdf/divisor-cycles.pdf) · [LaTeX](../article/divisor-cycles.tex) · [Lean examples](../Certificates/DivisorOrbit.lean) · [Verification commands](../article/README.md)

Fix a prime p and positive integers x, q with 4x = p + q and 2 < q < p. A successful slice means that x extends to a representation of 4/p with x < y < z. A failed slice leaves other first denominators available.

[Opposite.lean](../ErdosStraus/Opposite.lean) gives the starting point. The slice succeeds if and only if some two divisors A and B of px add to a multiple of q. Indeed if A > B and A+B = kq, take y = kpx/A and z = kpx/B. The converse follows by splitting a divisor of (px)² between the two copies of px.

## What repeated factors buy us

Suppose r^a M divides px and r^h is 1 modulo q for some positive h. Pick any starting residue c and follow the cycle c, cr, cr², … modulo q. The cycle has at most h positions. Mark each position hit by a divisor of M in one color and each hit by the negative of a divisor in another. Count distinct marks of each color as U and V.

If both colors occur, failure requires

    U + V + 2a ≤ h.

Multiplying M by r retains every mark and adds the next position after each one. Until a color fills the cycle it must grow by at least one position at every step. If it fills the cycle it meets the other color. After a steps, any overlap gives opposite divisors of px. This proves the bound even for composite q and r. See [cycle_capacity](../ErdosStraus/CyclicBlock.lean).

If r is prime, px = r^a M and h ≤ 2a+1, the criterion becomes exact. A slice succeeds precisely when **some cycle contains both colors before expansion**. Sufficiency follows from the bound. Conversely every divisor of px has the form r^j d with d dividing M. Removing the factors r from a pair of opposite divisors moves each mark within the same cycle.

For example, p = 2,689, q = 15 and x = 676 give px = 2² × 454,441. Powers of 2 modulo 15 cycle through 1, 2, 4, 8. The first color contains 1 and the second contains −13 ≡ 2. Two factors of 2 suffice because 4 ≤ 2·2+1. Neither 2 nor p has a power equal to −1 modulo 15.

## A test using just the prime factorization

Suppose q = 6h+1 is prime, h is odd, 2 has order h modulo q, and x = 2^a m with 2a+1 ≥ h. Raise the prime factors of m to the h-th power modulo q, retaining multiplicity. The powers of 2 all map to 1. [IndexSix.lean](../ErdosStraus/IndexSix.lean) and [IndexSixFactors.lean](../ErdosStraus/IndexSixFactors.lean) show that exactly two kinds of list can fail.

* Every entry w satisfies w³ = 1 modulo q.
* Every entry is 1 or a primitive sixth root of unity. Each of the two primitive sixth roots occurs at most once.

At [shift 31](../ErdosStraus/ShiftThirtyOne.lean), h = 5 and a = 2 suffice. The two sets are {1, 5, 25} and {1, 6, 26}. The values 6 and 26 multiply to 1 modulo 31. Squaring either moves outside the second set.

| p | x | m | Prime factors of m | Fifth powers mod 31 | Result at x |
| ---: | ---: | ---: | --- | --- | --- |
| 3,889 | 980 | 245 | 5 × 7 × 7 | 25, 5, 5 | Fails in the first set |
| 30,241 | 7,568 | 1,892 | 2 × 2 × 11 × 43 | 1, 1, 6, 26 | Fails in the second set |
| 65,521 | 16,388 | 4,097 | 17 × 241 | 26, 26 | Succeeds because 26 repeats |

With just one factor of 2, p = 54,121 gives x = 13,538 = 2 × 7 × 967. The images 5 and 26 escape both sets, yet the slice fails. The same prime succeeds at x = 13,532. The [certificate](../Certificates/DivisorOrbit.lean) proves the failed slice by checking the complete divisor list. At shift 223, h = 37 and a = 18 suffice. This requires p + 223 to be divisible by 2²⁰.

## The even case at shift 31

Now take **every** prime p > 31 with p ≡ 1 modulo 8 and write x = 2m = (p+31)/4. This includes the six remaining classes modulo 840. [ThreeFactors.lean](../ErdosStraus/ThreeFactors.lean) gives the complete rule. Use the same two tests on the fifth powers as above, now factoring m = x/2. A third way to fail is possible. List the original prime residues modulo 31, strike out all copies of 1, and keep the repetitions. Failure also occurs if this list fits inside any one row below, in any order.

```
11  21  18
22  22  10
26  26  20
 7   6   6
19  17  17
28  12  24
22  22  17  17
```

These three ways exhaust failure. For 54,121 the original residues are 7 and 6, so the fourth row explains the example.

**A short certificate for success.** If x works, there is a product n of at most three prime factors of m, counted with multiplicity, and divisors u, v of 2n with 31 dividing u+v or 1+4uv. The first denominator stays 2m. For p = 765,241, x = 191,318 and m = 17² × 331. Take u = 289 and v = 331. Their sum is 20 × 31. No choice using only two factors works. [Lean checks sharpness](../Certificates/Products.lean) and the triple (191318, 8846185960, 10131790840).

The [paper proof](../output/pdf/divisor-cycles.pdf) treats a general family with a = (h−3)/2, including shift 223 at a = 17. The exact three-factor classification is formalized at 31. [SixthSupport.lean](../ErdosStraus/SixthSupport.lean) separately gives a sufficient condition over the wider range a ≥ 1, h ≤ 3(a+1). At least five images different from 1, with at least one whose cube differs from 1, force success. This applies at 223 as early as a = 12.

## The earlier one-sided test

[DivisorOrbit.lean](../ErdosStraus/DivisorOrbit.lean) treats powers of p with p^d ≡ −1 modulo q. If a single cycle contains at least d distinct divisor residues of x then the slice succeeds. Starting from 1, it also suffices to have a list of d−1 factors whose product divides x, each a power of p modulo q and each having a power equal to −1. Repetitions count.

This resolves an example missed by our [earlier counting bound](counting.md). For p = 1,201, shift 11 has d = 5 and x = 303 supplies just four residues. The slice really fails. Shift 23 has d = 11 and x = 306 supplies twelve. One solution is (306, 21,618, 61,251).

## Scope and precedents

[Dahan, Theorem 9.10](https://arxiv.org/pdf/2611.08717#page=84) studies growth of divisor residues. [Houze, Theorem CS](https://aixiv.online/pdf/2611.00365v3#page=15) uses successive subgroup indices to cover residue classes. The informal [CENTL notes, §7](https://github.com/nightwarelabz/centl/blob/main/research/erdos-straus/BINARY-R-KNESER-DEFECT.md) also discuss an index-six obstruction with an additional nonresidue hypothesis. We make no priority claim. None of our tests yet guarantees a successful choice of q for every prime p.
