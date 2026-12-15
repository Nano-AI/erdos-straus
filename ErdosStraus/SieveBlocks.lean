module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite counting step to turn uniform avoidance estimates into
lower bounds for the number of different successful indices. -/
public section
namespace ErdosStraus
open Finset

/-- Color the indices so that each belongs to just one block. If any
selection of at least k of the 2k blocks is avoided by at most U inputs,
at most 2^(2k)*U inputs have fewer than k successful indices. No
independence of the tests is assumed. -/
theorem few_hits_of_avoidance (P I : Finset ℕ) (hits : ℕ → Finset ℕ) (color : ℕ → ℕ)
    {k U : ℕ} (size : I.card = 2*k)
    (avoid : ∀ J ⊆ I, k ≤ J.card →
      (P.filter (fun p => Disjoint J ((hits p).image color))).card ≤ U) :
    (P.filter (fun p => (hits p).card < k)).card ≤ 2^(2*k)*U := by
  let sets := I.powerset.filter (fun J => k ≤ J.card)
  let miss (J : Finset ℕ) := P.filter (fun p => Disjoint J ((hits p).image color))
  have cover : P.filter (fun p => (hits p).card < k) ⊆ sets.biUnion miss := by
    intro p hp
    obtain ⟨mem,lt⟩ := mem_filter.mp hp
    let C := (hits p).image color
    have le : C.card ≤ (hits p).card := card_image_le
    have big := le_card_sdiff C I
    exact mem_biUnion.mpr ⟨I \ C,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by omega⟩,
      mem_filter.mpr ⟨mem,sdiff_disjoint⟩⟩
  calc
    _ ≤ (sets.biUnion miss).card := card_le_card cover
    _ ≤ ∑ J ∈ sets, (miss J).card := card_biUnion_le
    _ ≤ ∑ _J ∈ sets, U := by
      apply sum_le_sum
      intro J h
      obtain ⟨mem,big⟩ := mem_filter.mp h
      exact avoid J (mem_powerset.mp mem) big
    _ = sets.card*U := by simp
    _ ≤ I.powerset.card*U := Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ = _ := by rw [card_powerset,size]

end ErdosStraus
