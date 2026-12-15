import ErdosStraus.ExactDensity
import ErdosStraus.IntegerDensity
import Mathlib.Tactic.NormNum.Prime

/-! The four printed triples, in the same order as the article.
No primality oracle, floating point arithmetic or external data are needed. -/
namespace ErdosStraus.Article
open Finset

abbrev P : ℕ := 68041
def A : Finset ℕ := {17016,17750,408246,50339000,1811591625,5137673848500}
def C : Finset ℕ := {17028,17250,1224738,16318500,1760560875,1665490587750}

theorem prime : P.Prime := by norm_num [P]

theorem no_early_split (t : ℕ) (ht : 0 < t) (le : t ≤ 5) : ¬SplitHit P t := by
  have test : ∀ a b : Fin 6, 0 < a.val → 0 < b.val → b.val ≤ a.val → b.val ∣ a.val^2 →
      ¬ ((4*a.val-1) ∣ P+4*b.val ∨ (4*a.val-1) ∣ 4*P*b.val+1) := by decide +kernel
  intro hit
  obtain ⟨r,hr,h,dr,bad⟩ := (split_hit_iff_small ht).mp hit
  exact test ⟨t,by omega⟩ ⟨r,by omega⟩ ht hr h dr bad

theorem no_early_multiple {x t u : ℕ} (hx : 0 < x) (ht : 0 < t) (hu : 0 < u)
    (eq : 4 / (P : ℚ) = 1 / (x : ℚ) + 1 / ((P*t : ℕ) : ℚ) + 1 / ((P*u : ℕ) : ℚ)) :
    5 < t := by
  by_contra! le
  exact no_early_split t ht le (split_of_two_multiples prime hx ht hu eq)

theorem first_is_six : TwoMultiples P 6 ∧ ∀ t, 0 < t → t < 6 → ¬TwoMultiples P t := by
  constructor
  · exact (two_multiples_iff_split prime (by decide)).mpr ⟨4,9,by decide +kernel⟩
  · exact fun t ht le h => no_early_split t ht (by omega) ((two_multiples_iff_split prime ht).mp h)

theorem printed_pairs :
    P % 840 = 1 ∧ FractionPair P 5 A ∧ FractionPair P 5 C ∧ (A ∪ C).card = 12 := by
  have a : DenominatorPair P 5 A :=
    ⟨6,17750,408246,1811591625,17016,50339000,5137673848500,by decide +kernel⟩
  have c : DenominatorPair P 5 C :=
    ⟨18,17250,1224738,1760560875,17028,16318500,1665490587750,by decide +kernel⟩
  exact ⟨by decide,a.fractions prime.pos,c.fractions prime.pos,by decide +kernel⟩

#print axioms conjecture_iff_primes
#print axioms two_multiples_iff_divisor_split
#print axioms two_multiples_iff_split
#print axioms late_multiples_iff
#print axioms split_of_two_multiples
#print axioms paired_fractions_in_progression
#print axioms infinitely_many_paired_primes
#print axioms paired_on_multiples
#print axioms paired_products_in_progression
#print axioms first_multiple_iff
#print axioms early_when_even
#print axioms density_of_progression
#print axioms positive_lower_density
#print axioms five_exclusions_iff
#print axioms delayed_five_density
#print axioms delayed_five_conditional
#print axioms pairs_of_divisors
#print axioms large_reciprocal_block_ap
#print axioms Variance.rare_of_batches
#print axioms missing_pairs_rare
#print axioms prime_exceptions_density_zero
#print axioms one_in_delayClasses
#print axioms delayPeriod_valid
#print axioms delay_density
#print axioms paired_density
#print axioms paired_five_density
#print axioms paired_five_conditional
#print axioms pairs_in_every_class
#print axioms avoid_denominators
#print axioms strict_first_multiple
#print axioms integer_pairs_of_factors
#print axioms integer_pairs_density
#print axioms no_early_multiple
#print axioms first_is_six
#print axioms printed_pairs
end ErdosStraus.Article
