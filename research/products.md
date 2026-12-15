# Can both divisor tests keep failing?

[Article, §§9–14](../output/pdf/divisor-cycles.pdf) · [Lean equivalence](../ErdosStraus/Adjacent.lean) · [Python implementation](products.py) · [Tests](../test_products.py)

The open question is whether each prime p in the six classes 1, 121, 169, 289, 361, 529 modulo 840 passes either test for some positive s with 2s < p. [Lean proves](../ErdosStraus/Adjacent.lean) that this statement is equivalent to the Erdős–Straus conjecture for every integer n ≥ 2. Scaling the denominators by n/p handles each multiple of a solved prime p.

## Two tests at step s

Let p be a prime congruent to 1 modulo 4. We only use positive divisors. Set R = 4s−1. Let a be the least nonnegative residue of −p modulo 4s and b its multiplicative inverse modulo 4s. They exist since p is odd and s < p.

| Test | Try | Success |
| --- | --- | --- |
| Split, modulo 4s−1 | Each r dividing s² with r ≤ s | R divides p+4r or 4pr+1 |
| Product, modulo 4s | Each D dividing s and c in {a,b} | c ≤ 2s and c divides 4sD+1 |

Either success gives a solution. For example, **p = 26,041** first succeeds at s = 17. Here a = 3 and D = 1 works because 3 divides 69. The resulting triple is (6,511, 57,348,888, 3,899,275,176). The split fails at this step.

For **p = 78,121**, the first success comes from the split at s = 3. Take r = 3. Then 11 divides 78,121 + 12 and we get (21,306, 234,363, 1,664,446,026). Requiring both tests to succeed at the same step would postpone success until s = 1,776. The conjecture needs only one of them.

## Why a product determines an entire triple

Take an increasing solution x < y < z with exactly one multiple of p, called Type I. The multiple must be z. Put k = z/p. The [bijection](../ErdosStraus/ProductTriple.lean) labels this triple by the integer d = xk/y. For fixed p the admissible labels are exactly the positive d satisfying

    4x = p+q,    2 < q < p,    d divides x²,    q divides 4d+1

for some integers x and q. The reconstruction is

    k = (x+pd)/q,    y = xk/d,    z = pk.

For the example p = 26,041, the label is d = 17. Its eligible shift q = 3 gives x = 6,511 and k = 149,736. The same x is the very first denominator a direct search would try. That search succeeds on its first attempt, while the two tests above have to reach s = 17.

The subtle point is uniqueness across different x. Suppose two shifts q and v work with q < v. Their difference is 4t, where t is the difference of the two first denominators. Each first denominator is divisible by the least positive s with d dividing s². Hence s divides t and d divides t².

The [descent lemma](../ErdosStraus/NoSwap.lean) applies to any numerator n ≥ 2. If q and v divide nd+1, v = q+nt, t > 0 and d divides t², then qv = nd+1 and both q and v are 1 modulo n. For n = 4 this is impossible since the shifts are 3 modulo 4. This is why the same d cannot produce two different increasing Type I triples.

For one fixed d we can therefore count the allowed residues without duplication. Each divisor q of 4d+1 congruent to 3 modulo 4 gives a distinct reduced class −q modulo 4s. The finite exceptions p ≤ 4d+1 do not affect the limiting fraction. [Lean proves the fraction](../ErdosStraus/ProductDensity.lean) among primes congruent to 1 modulo 4 is twice the number of eligible q divided by φ(4s). For d = 26 the four shifts 3, 7, 15 and 35 give classes 101, 97, 89 and 69 modulo 104. The limit is 2 × 4/48 = **1/6**.

## Why two residues suffice

For the least s above we have d = sD with D dividing s. Conversely among all such factorizations, s is minimal exactly when s/D is squarefree. This [minimality condition](../ErdosStraus/ProductSearch.lean) prevents duplicate labels when enumerating triples.

Write qv = 4sD+1 with q congruent to −p modulo 4s. Then v is congruent to b. Since D ≤ s, at least one of q and v is at most 2s. That smaller factor is a or b. Testing them avoids factoring 4sD+1. For counting, retain q < p. For existence alone the formula still yields a solution when q > p, possibly with the first two denominators reversed. [TwoResidues.lean](../ErdosStraus/TwoResidues.lean) proves the alternatives and handles overlap.

In Type II, two denominators are multiples ps and pZ of p. The [split proof](../ErdosStraus/Construction.lean) reduces existence to finding ef = s² with R dividing p+4e. Taking r to be the smaller factor gives the two congruences in the table. Every solution of either type yields a valid step with 2s < p.

## A prescribed first success

Choose T with Q = 4T−1 prime and greater than 7. Put L = (Q+1)(Q−1)!. The Chinese remainder theorem and Dirichlet's theorem give arbitrarily large primes with

    p ≡  1 modulo L
    p ≡ −1 modulo Q.

All are 1 modulo 840. Through T, both product residues equal 4s−1 > 2s. Before T the split has p ≡ 1 modulo R, which would require R to divide 4r+1. This is impossible since 0 < 4r+1 < 2R and the two numbers differ modulo 4. At T, r = T succeeds. Such T are unbounded. The proof applies to these specific tests. The [older seven searches](simultaneous.md) use different indices.

There is a further distinction between a product index and a first denominator. For primes in this construction with p > Q, both types have a solution at x = (p+Q)/4. The Type I solution there has d = x. Its least product index must exceed T, even though the split has already succeeded at T.

## When the product succeeds first

[ProductFirst.lean](../ErdosStraus/ProductFirst.lean) reverses the roles. Let T = 12j+5 be prime, j ≥ 1. Choose p congruent to 1 modulo 840 and modulo each m ≤ 4T with T not dividing m. Require p ≡ −3 modulo T. These conditions define a reduced arithmetic progression since T > 7. Take p > 4T prime in it.

Every earlier product fails. At T we have 4T dividing p+3 and 3 dividing 4T+1, so D = 1 and q = 3 work. The split fails through T unless T divides 4s−1. Only one such modulus occurs, namely 3T at s = 9j+4. Reducing the split test modulo T and using r ≤ s < T gives two possibilities.

* If 4r ≡ 3 modulo T then r = 3j+2. Since s = 3r−2, the condition r dividing s² would give r dividing 4, impossible for r ≥ 5.
* If 12r ≡ 1 modulo T then r = 7j+3. Since 7s = 9r+1, the same condition gives r dividing 1, also impossible.

Thus only the product succeeds at T. Dirichlet's theorem gives arbitrarily large choices of T in this class. **The successful shift is still q = 3.** An algorithm starting with x = (p+3)/4 would find a solution immediately. This is why the choice of search index matters.

## How often a finite pattern recurs

Fix B and record the two yes/no outcomes separately at each step through B. [AdjacentDensity.lean](../ErdosStraus/AdjacentDensity.lean) handles any property determined by these data. Let W be a common multiple of 840 and all the moduli 4s and 4s−1 through B. Count the reduced residues modulo W that are 1 modulo 840 and satisfy the property. Dividing that count by φ(W) gives the exact limiting fraction **among all primes**. The proportion stays the same if we also require any fixed K pairs of solutions with 6K distinct denominators and pair indices t > B. Each such t is a Type II multiplier and gives a Type I shift 4t−1. The associated product step can differ from t.

One prime p > 4B congruent to 1 modulo 840 already proves its pattern has positive density. Indeed W = (max(7,4B))! is allowed and p is coprime to W. The prime number theorem for arithmetic progressions gives the fraction above. The [earlier density theorem](../ErdosStraus/PrimePairs.lean) shows that adding the requirement on pairs removes a set of relative prime density zero.

At B = 17, [direct enumeration](../test_products.py) gives three different patterns in which the first sixteen steps fail completely.

| Prime | Split at 17 | Product at 17 |
| ---: | :---: | :---: |
| 21,841 | Yes | No |
| 26,041 | No | Yes |
| 2,610,721 | Yes | Yes |

All three patterns recur on a positive proportion of primes. B and K are fixed before passing to the limit. This argument gives no guarantee that a hit occurs when the number of steps grows with p.

## Reproducing the checks

Run these commands in the repository root. The Python searches assume p is prime. The tests compare increasing Type I triples with a separate enumeration of the original equation and compare both branches with direct divisor tests.

```sh
lake build
lake env lean Certificates/Products.lean
python3 -B -m research.products
python3 -B -m unittest -v test_products test_cycles
```

[Bradford, Propositions 1 and 3](https://arxiv.org/pdf/2403.16047#page=2) uses a pair of parameters, with his divisor equal to x²/d here. [Elsholtz and Tao, Proposition 1.9](https://arxiv.org/pdf/1107.1010#page=7) credit Nakayama for the related congruences. [Dahan, Proposition 2.10](https://arxiv.org/pdf/2608.24035v2#page=6) treats the product test for a given shift. We make no claim of priority.
