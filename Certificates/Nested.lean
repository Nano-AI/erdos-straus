import ErdosStraus.Nested
import ErdosStraus.NestedForms
import ErdosStraus.NestedSign
import ErdosStraus.NestedDensity
import ErdosStraus.NestedChain
import ErdosStraus.NestedContinuant
import ErdosStraus.NestedFrobenius
import ErdosStraus.NestedCover

open ErdosStraus ErdosStraus.Nested Filter
open scoped Topology

#print axioms Test.solvable
#print axioms test_iff
#print axioms below
#print axioms test_iff_cubic
#print axioms test_iff_factor
#print axioms test_iff_mutual
#print axioms test_iff_cover
#print axioms test_iff_word
#print axioms test_iff_word_one
#print axioms excess_iff_cubic
#print axioms test_iff_coins
#print axioms cubic_min
#print axioms general
#print axioms rep_of_shift
#print axioms both_of_one_mod
#print axioms witness_sign
#print axioms Test.not_square
#print axioms witness_nonresidue
#print axioms no_witness_below
#print axioms not_test_105
#print axioms rich_almost_all
#print axioms almost_all
#print axioms delay
#print axioms two_squares_of_not_test
#print axioms chain_iff
#print axioms no_chain_73
#print axioms odd_pairs

/-- For a prime p the test is: k divides p+a and 4a divides p+k. -/
example (p : ℕ) (hp : p.Prime) :
    (∃ g k, 0 < g ∧ k ∣ 4*g+1 ∧ 4*g ∣ p+k) ↔ ∃ a k, 0 < a ∧ k ∣ p+a ∧ 4*a ∣ p+k :=
  test_iff_mutual hp

/-- No perfect square passes. -/
example (n : ℕ) (t : ∃ g k, 0 < g ∧ k ∣ 4*g+1 ∧ 4*g ∣ n+k) : ¬IsSquare n :=
  Test.not_square t

/-- 105 is not a square and fails. -/
example : ¬∃ g k, 0 < g ∧ k ∣ 4*g+1 ∧ 4*g ∣ 105+k :=
  not_test_105

/-- The proportion of primes up to H that are odd and fail tends to zero. -/
example : Tendsto (fun H => proportion (Nat.primesLE H)
    (fun p => p ≠ 2 ∧ ¬∃ g k, 0 < g ∧ k ∣ 4*g+1 ∧ 4*g ∣ p+k)) atTop (𝓝 0) :=
  almost_all

/-- No fixed cutoff: arbitrarily large primes 1 mod 840 fail at every g ≤ B. -/
example (B N : ℕ) : ∃ p, p.Prime ∧ N < p ∧ p ≡ 1 [MOD 840] ∧
    (∃ g k, 0 < g ∧ k ∣ 4*g+1 ∧ 4*g ∣ p+k) ∧
    ∀ g k, 0 < g → g ≤ B → k ∣ 4*g+1 → ¬ 4*g ∣ p+k := by
  obtain ⟨p,hp,lt,mod,r,miss⟩ := delay B 1 N
  exact ⟨p,hp,lt,mod,r.test one_pos,miss⟩

/-- A prime 1 mod 4 has a solution x | y | z exactly when p+1 has a divisor 3 mod 4. -/
example (p : ℕ) (hp : p.Prime) (hm : p % 4 = 1) :
    (∃ x c d, 0 < x ∧ 0 < x*c ∧ 0 < x*c*d ∧
      4*x*(x*c)*(x*c*d) = p*((x*c)*(x*c*d) + x*(x*c*d) + x*(x*c))) ↔
    ∃ q, q % 4 = 3 ∧ q ∣ p+1 :=
  chain_iff hp hm

#print axioms cover_hk
#print axioms cover_ak_of_k
#print axioms cover_ak_of_a
#print axioms cover_ah
#print axioms eleven_hk
#print axioms eleven_ak_of_k
#print axioms eleven_ak_of_a
#print axioms eleven_ah
#print axioms eleven_cover
#print axioms test_of_mod_44
#print axioms rep_of_typeI
#print axioms rep_of_typeII
#print axioms solvable_of_mod_143
