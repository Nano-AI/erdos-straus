# A stopping rule for both kinds of solutions

**Lean result.** For a prime `p ≡ 1 mod 4`, take a positive integer K and put `A = 4K+3`. If

```
p ≤ A(2K+1)
p³ + 7Ap² < 16(A²−1)(K+1)³
```

then `Solvable p` is equivalent to at least one successful test in rounds 1 through K. See [solvable_iff_window](../ErdosStraus/TypeIWindow.lean). These inequalities give a cutoff growing like `(p³/256)^(1/5)`. They do not force a test to succeed.

The exponent 3/5 and the two products below come from [Elsholtz and Tao, §3 and Remark 3.1](https://arxiv.org/pdf/1107.1010#page=18). Here we give an explicit integer cutoff, a Lean proof and a matching [Python search](../window_search.py). Round counts measure how many indices we need. Factoring the integers at one index can still take considerable time.

## The five tests at round j

* **First denominator x.** Set `x = floor(p/4)+j` and solve for y and z by [factoring the hyperbola](../log_window.py).
* **Scaled denominator t.** Set `t = j` and try [two remainders](construction.md) to obtain a solution with a denominator equal to pt.
* **Last denominator.** Set `v = 4j−1` and `Z = (pv+1)/4`. Test the divisors of Z² for a solution with `z = pZ`.
* **Product h.** For each `uc = j`, try divisors a of `pu+c` with `0 < a < p`. Require that `d = (p+a)/(4j)` be an integer.
* **Product g.** For each `cd = j`, try divisors a of `p²+4cj` with `0 < a < p`. Require that `u = (p+a)/(4j)` be an integer. We can skip d if it is a square modulo p.

Both product tests give `4ucd = p+a` and `a | pu+c`. For g use `4cd(pu+c) = p²+4c²d+ap` and the coprimality of a with 4cd. Put `b = (pu+c)/a`. The triple is

```
x = ucd       y = bcd       z = pubd.
```

The identity `4ucdb = p(u+b)+c` verifies the equation. [TypeIWindow.lean](../ErdosStraus/TypeIWindow.lean) proves the reconstruction, the equivalent divisor test for g and the sign condition on d.

## Why the cutoff suffices

Order a solution as `x < y < z`. For these primes the inequalities are strict and p divides z. If p also divides y, the [two-index argument](README.md#a-shorter-cutoff-for-triples-with-two-multiples-of-p) covers the solution with x or t using the first inequality.

Otherwise write `z = pZ`, `4Z = pv+1` and `4x = p+a`. Suppose the first and last denominator indices both exceed K. Then `a,v ≥ A` and `a < p`. The [pair calculation](../ErdosStraus/Depth.lean) gives a positive integer ℓ with

```
x+y = vℓ      xy = Zℓ      (av−1)ℓ = 4x².
```

So ℓ divides `x(x+y)−xy = x²`. Reducing the fraction ℓ/x gives positive integers u, c, d with `x = ucd` and `ℓ = c²d`. Since `ay = px+ℓ = cd(pu+c)` and a is coprime to x, a divides `pu+c`. The products `g = cd` and `h = uc` satisfy

```
g²h = xℓ
16(av−1)g²h = (p+a)³.
```

Multiply the identity by A/a. On the left `Av−A/a ≥ A²−1`. On the right, expanding the cube and using `A ≤ a ≤ p` gives at most `p³+7Ap²`. Hence

```
16(A²−1)g²h ≤ p³+7Ap² < 16(A²−1)(K+1)³.
```

At least one of g and h is at most K.

## Why some indices duplicate other tests

[ProductPrimes.lean](../ErdosStraus/ProductPrimes.lean) proves two observations.

* A product test succeeds at 1 exactly when p+1 has a divisor equal to 3 modulo 4. Use `u = c = 1`. The g test at 1 is excluded by the sign condition on d.
* If a prime `r ≡ 3 mod 4` divides p−1, a product hit at r already gives a first or last denominator hit at `(r+1)/4`. The g test would require d equal to 1 or r, both squares modulo p. For h the two factorizations of r give a dividing either `p+r` or `pr+1`, with `a ≡ −1 mod r`. These yield the respective earlier divisor tests.

In particular, for p equal to 1 modulo 12 a product hit at 3 cannot be the first success of the combined search. Other tests can still succeed first at 3.

## A selected set of difficult primes

For `p = 51,586,428,721`, the earlier three tests first hit at round 12. The product h works immediately because `p+1 = 239 × 215,842,798` and 239 is 3 modulo 4. Taking `d = (p+239)/4` and `b = 215,842,798` gives `(d, bd, pbd)`.

All 30 primes listed at the end of [the earlier scan](../three_routes_1e11.txt) have a product certificate with h at most 6. [LateProducts.lean](../Certificates/LateProducts.lean) verifies the positive certificates independently of the scan. It makes no claim about first successful rounds, primality or completeness of the list. [The Python tests](../test_window_search.py) check the list against the saved scan, recover the first hit for each row, and compare full solution sets with direct enumeration for every prime equal to 1 modulo 4 below 1,000 and for 1,201.

The selection was based on the earlier tests. No bound of six rounds for other primes follows. See [the conditional obstruction to every fixed bound](simultaneous.md).

## Reproduce

```sh
lake build
lake env lean Certificates/LateProducts.lean
python3 -B -m unittest -v
python3 -B window_search.py 51586428721
python3 -B window_search.py --all 1201
```

For larger products, `uv run window_search.py 51586428721` enables optional accelerated factorization. Use `--all` only when a complete search is affordable.
