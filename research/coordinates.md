# How simple can one denominator be?

[Quadratic formulas](../output/pdf/coordinate.pdf) · [The cubic case](../output/pdf/cubic.pdf) · [Lean checks](../Certificates/Coordinate.lean)

One way to use the surface is to write down a formula for just one coordinate w. The other two denominators can then be found by a divisor test. How large a collection of formulas does this really give us?

## An example that excludes every degree

At the prime p = 139,819,681 we have

```
4/p = 1/35281602 + 1/3775131387 + 1/4933062336808962.
```

Pick **any** solution at this prime and **any** one of its three denominators w. Try to write

```
E w = D + C p + B p² + A p³.
```

Here E can be any integer from 1 through 11, and B, C and D can be any integers from −11 through 11. The integer A can be arbitrarily large, positive or negative. [Lean proves](../ErdosStraus/CoordinatePolynomial.lean) that every such attempt fails. This includes polynomials of any degree whose first three coefficients meet the bounds. All higher terms combine into A p³.

There is an important restriction. The result concerns exact integer formulas with those small coefficients. It allows other constructions, including larger coefficients and formulas that use divisors of expressions involving p.

## Why a whole family reduces to a few tests

Take a prime p congruent to 1 modulo 4, an integer H ≥ 4, and p > 300 H⁵. A quadratic formula means E w = F p² + C p + D with 1 ≤ E ≤ H and all three signed coefficients bounded in absolute value by H.

[The first equivalence](../ErdosStraus/CoordinateQuadratic.lean) says that some entry of a given solution has such a formula exactly when some entry of that solution has one of the forms

```
(p + a)/4         p t         p (p v + 1)/4
```

with a, t or v between 1 and H. The entry can change. If all integers from 1 to 4H are squares modulo p, [the same entry](../ErdosStraus/CoordinateExact.lean) has to fit the first or last form. For H ≤ 11 this last equivalence [survives adding any multiple of p³](../ErdosStraus/CoordinateDigits.lean).

For the example above, 47 is the first positive nonsquare modulo p. With H = 11 the only possible a or v are 3, 7 and 11, since the expressions must be integers. [The certificate](../ErdosStraus/CoordinateExamples.lean) excludes all six choices using the prime factors of the corresponding numbers. The proof covers every solution without enumerating them.

The step allowing the arbitrary multiple of p³ uses [a descent on a quadratic equation](../ErdosStraus/CoordinateVieta.lean). When its recurrence has integer coefficients, [the last step](../ErdosStraus/CoordinateTerminal.lean) gives both a factorization and a divisibility condition on p. The remaining small cases are in [CoordinateDoubleBound](../ErdosStraus/CoordinateDoubleBound.lean) and [CoordinateCubic](../ErdosStraus/CoordinateCubic.lean).

## A limit at height 16

The equivalence for the same marked entry fails at height 16. At p = 45,892,056,633,361, the three denominators

```
11473014915738
173792518616685809199
40271825914652679553717951397033719043802
```

give a solution. Its last entry w satisfies 12w = 5p³ + 16p² + 3p. Every integer from 1 through 64 is a square modulo p. Yet w matches neither of the two outer forms. [Lean proves](../ErdosStraus/CoordinateSharp.lean) that 16 is the **minimum** height for this particular w, even with an unrestricted coefficient of p³. The proof compares successive remainders modulo p to force all five coefficients.

[A second certified prime](../ErdosStraus/CoordinateSixteen.lean), congruent to 169 modulo 840, produces the same obstruction with a nonintegral recurrence. Both examples have 67 as their first positive nonsquare. [The follow-up paper](../output/pdf/tail.pdf) estimates how often exceptions can occur. It gives an upper bound for heights 12 through 15. Whether exceptions exist at these intermediate heights remains open here. The frequency estimates are paper arguments.

## What happens at squares

[A separate Lean theorem](../ErdosStraus/CoordinateMany.lean) allows any fixed H and any requested number K of solutions. There are arbitrarily large primes p ≡ 1 modulo 840 with a solution at p and more than K strictly increasing solutions at N = p². In **every** solution at N, no denominator w satisfies

```
E w ≡ C N + D  (mod N²),      1 ≤ E ≤ H,    |C|, |D| ≤ H.
```

Here the variable is N, so the modulus is p⁴. This theorem shows how a simple formula can fail even when solutions are plentiful. It does not give a prime without solutions.
