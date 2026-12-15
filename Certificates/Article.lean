import ErdosStraus.PairedTheorem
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
  exact no_early_split t ht le (split_of_two_multiples prime hx ht hu (by unfold P; omega) eq)

theorem printed_pairs :
    P % 840 = 1 ∧ FractionPair P 5 A ∧ FractionPair P 5 C ∧ (A ∪ C).card = 12 := by
  have a : DenominatorPair P 5 A :=
    ⟨6,17750,408246,1811591625,17016,50339000,5137673848500,by decide +kernel⟩
  have c : DenominatorPair P 5 C :=
    ⟨18,17250,1224738,1760560875,17028,16318500,1665490587750,by decide +kernel⟩
  exact ⟨by decide,a.fractions prime.pos,c.fractions prime.pos,by decide +kernel⟩

#print axioms split_of_two_multiples
#print axioms paired_fractions_in_progression
#print axioms infinitely_many_paired_primes
#print axioms no_early_multiple
#print axioms printed_pairs
end ErdosStraus.Article
