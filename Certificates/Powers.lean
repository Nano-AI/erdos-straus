import ErdosStraus.PowerSimultaneous

/- Existence, size and disjointness are checked here. Statements comparing
the entries with those at a different exponent are proved in the paper. -/
open ErdosStraus ErdosStraus.Powers

#print axioms Pack.solvable
#print axioms pack_of_divisors
#print axioms power_pack
#print axioms Index.primitive
#print axioms Index.factor
#print axioms support_bound
#print axioms subproducts_one
#print axioms select_primes
#print axioms many_divisors
#print axioms pack_of_indices
#print axioms grid
#print axioms odd_factor
#print axioms sign_twist
#print axioms seed_prime
#print axioms bounded_seed
#print axioms nonsquare_base
#print axioms reduce_numerator
#print axioms seeds_up_to
#print axioms index_threshold_multiples
#print axioms index_threshold
#print axioms grid_threshold
#print axioms high_powers
#print axioms superpolynomial

example (B m k : ℕ) (hb : 1 < B) (hm : 0 < m) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Pack B m (B^n) (n^k) :=
  superpolynomial hb hm k

#print axioms enough_primes
#print axioms small_odd_primes
#print axioms many_indices
#print axioms subset_threshold
#print axioms dimension_bounds
#print axioms many_at_multiples

example (B m : ℕ) (hb : 1 < B) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ N : ℕ, 0 < N → B^n ∣ N → Pack B m N (2^(2^(subsetDimension n)+1-m)) :=
  many_at_multiples hb hm

#print axioms many_divisors_mod
#print axioms many_indices_sharp
#print axioms reserve_indices
#print axioms uniform_at_multiples
#print axioms SameCore.eq
#print axioms Choice.identity
#print axioms Choice.mixed
#print axioms Choice.recover_a
#print axioms Choice.recover_f
#print axioms Choice.recover
#print axioms across_of_choices
#print axioms simultaneous_powers

example (B m : ℕ) (hb : 1 < B) (hm : 0 < m) :
    Across B m (fun n => 2^(2^(subsetDimension n))) :=
  simultaneous_powers hb hm
