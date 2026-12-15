import Mathlib.Tactic.IntervalCases
import ErdosStraus.Paired
import ErdosStraus.ProductPrimes
import ErdosStraus.CheckRound
import Mathlib.Tactic.NormNum.Prime

/-! A prime with first split at 12 and no divisor of p+1 equal to 3 mod 4.
The divisor 47 of 3p+2 constructs two solutions of different types. -/
namespace ErdosStraus.PairedPrime
open ErdosStraus.CheckRound
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev P : ℕ := 19385512430815383652801
abbrev H : ℕ := 9692756215407691826401

private def factors (e : ℕ) : List (ℕ × ℕ) :=
  [(2,e),(3,4),(5,2),(7,4),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),
    (31,1),(37,1),(41,1),(43,1)]

private theorem verified (e : ℕ) : Primes ((factors e).map Prod.fst) := by
  norm_num [factors,Primes]

theorem prime : P.Prime :=
  lucas 59 (factors 6) (verified 6) (by decide +kernel)

private theorem half_prime : H.Prime :=
  lucas 131 (factors 5) (verified 5) (by decide +kernel)

theorem no_first_product : ¬ ProductHit P 1 := by
  intro hit
  obtain ⟨a,da,mod⟩ := (first_product_iff prime (by decide)).mp hit
  rw [show P+1 = 2*H by decide] at da
  obtain ⟨u,v,du,dv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul da
  rcases (Nat.dvd_prime Nat.prime_two).mp du with rfl | rfl <;>
    rcases (Nat.dvd_prime half_prime).mp dv with rfl | rfl <;> revert mod <;> decide

theorem first_pair : PairedAt P 12 ∧ ∀ t, 0 < t → t < 12 → ¬ SplitHit P t := by
  refine ⟨paired_of_factor prime (a := 2) (c := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide),?_⟩
  intro t ht lt
  apply no_split_at_one ht
  interval_cases t <;> decide

#print axioms first_pair
#print axioms no_first_product
end ErdosStraus.PairedPrime

namespace ErdosStraus.PairedExample
open ErdosStraus.CheckRound
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev P : ℕ := 963889519870742275573963201
private def factors (e : ℕ) : List (ℕ × ℕ) :=
  [(2,e),(3,3),(5,2),(7,1),(11,1),(13,1),(17,2),(19,1),(23,1),(29,1),
    (31,1),(37,1),(41,1),(43,1),(659,1),(4567,1)]
private theorem verified (e : ℕ) : Primes ((factors e).map Prod.fst) := by
  norm_num [factors,Primes]

theorem prime : P.Prime :=
  lucas 47 (factors 6) (verified 6) (by decide +kernel)

theorem half_prime : ((P+1)/2).Prime :=
  lucas 83 (factors 5) (verified 5) (by decide +kernel)

theorem pairs : PairedAt P 12 ∧ PairedAt P 18 ∧ PairedAt P 42 ∧ PairedAt P 139320 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    apply paired_of_factor prime (a := 2) (c := 3) <;> decide

#print axioms pairs
#print axioms half_prime
end ErdosStraus.PairedExample
