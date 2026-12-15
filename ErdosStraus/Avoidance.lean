module

public import ErdosStraus.PairedProducts
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sort

/-! Discard pairs meeting a prescribed finite set of denominators.
The forbidden set may be chosen after the solutions are known. -/
public section
namespace ErdosStraus
open Finset

theorem ScaledFractionPair.card {n B k : ℕ} {S : Finset ℕ}
    (h : ScaledFractionPair n B k S) : S.card = 6 := by
  obtain ⟨_,x,y,z,X,Y,Z,_,_,_,_,a,b,c,d,e,_,_,_,_,_,_,_,_,rfl⟩ := h
  repeat' rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
  rfl

/-- Equality in the union count means each denominator belongs to just one pair. -/
private theorem separate_rows {N : ℕ} {S : Fin N → Finset ℕ} (size : ∀ i, (S i).card = 6)
    (count : (univ.biUnion S).card = 6*N) :
    ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
  let U : Finset (Σ _ : Fin N, ℕ) := univ.sigma S
  let f : (Σ _ : Fin N, ℕ) → ℕ := fun a => a.2
  have eq : U.image f = univ.biUnion S := by
    ext x
    rw [mem_image,mem_biUnion]
    constructor
    · rintro ⟨⟨i,y⟩,h,rfl⟩
      exact ⟨i,mem_univ _,(mem_sigma.mp h).2⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨⟨i,x⟩,mem_sigma.mpr ⟨hi,h⟩,rfl⟩
  have inj : Set.InjOn f ↑U := by
    apply card_image_iff.mp
    rw [eq,count]
    simp [U,card_sigma,size,Nat.mul_comm]
  intro i j ne
  apply disjoint_left.mpr
  intro x a b
  have same : (⟨i,x⟩ : Σ _ : Fin N, ℕ) = ⟨j,x⟩ :=
    inj (mem_sigma.mpr ⟨mem_univ _,a⟩) (mem_sigma.mpr ⟨mem_univ _,b⟩) rfl
  exact ne (congrArg Sigma.fst same)

/-- From K+L disjoint pairs one can keep K avoiding any L denominators. -/
theorem avoid_denominators {n B k K L : ℕ} {S : Fin (K+L) → Finset ℕ}
    (rows : ∀ i, ScaledFractionPair n B k (S i)) (count : (univ.biUnion S).card = 6*(K+L))
    (T : Finset ℕ) (small : T.card ≤ L) :
    ∃ f : Fin K ↪o Fin (K+L), (univ.biUnion (S ∘ f)).card = 6*K ∧
      Disjoint (univ.biUnion (S ∘ f)) T := by
  classical
  have sep := separate_rows (fun i => (rows i).card) count
  let ok (i : Fin (K+L)) := Disjoint (S i) T
  let bad := univ.filter fun i => ¬ok i
  have only : bad.card ≤ T.card := by
    have dd : (↑bad : Set (Fin (K+L))).PairwiseDisjoint (fun i => S i ∩ T) :=
      fun i _ j _ ne => (sep i j ne).mono inter_subset_left inter_subset_left
    calc
      bad.card = ∑ _i ∈ bad, 1 := by simp
      _ ≤ ∑ i ∈ bad, (S i ∩ T).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
        exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,ht⟩⟩
      _ = _ := (card_biUnion dd).symm
      _ ≤ T.card := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have keep : K ≤ (univ.filter ok).card := by
    have total := card_filter_add_card_filter_not (s := univ) ok
    rw [card_univ,Fintype.card_fin] at total
    unfold bad at only
    omega
  obtain ⟨G,sub,e⟩ := exists_subset_card_eq keep
  let f := G.orderEmbOfFin e
  refine ⟨f,?_,?_⟩
  · have dd : (↑(univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint (S ∘ f) :=
      fun i _ j _ ne => sep _ _ (f.injective.ne ne)
    rw [card_biUnion dd]
    simp only [Function.comp_apply]
    rw [sum_congr rfl (fun i _ => (rows (f i)).card)]
    simp [Nat.mul_comm]
  · exact (disjoint_biUnion_left _ _ _).mpr fun i _ =>
      (mem_filter.mp (sub (G.orderEmbOfFin_mem e i))).2

end ErdosStraus
