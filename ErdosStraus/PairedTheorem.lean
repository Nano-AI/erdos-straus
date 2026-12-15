module

public import ErdosStraus.PairedCount
public import ErdosStraus.DivisorSplit
public import Mathlib.Order.Preorder.Finite
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A formulation of the paired family in terms of unit fractions.
The excluded representations can have repeated or unordered denominators. -/
public section
namespace ErdosStraus

/-- Scaling a pair by k changes the link between the first and middle terms.
The six positive denominators are interleaved in strictly increasing order. -/
@[expose] def ScaledFractionPair (p B k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ t x y z X Y Z : ℕ, B < t ∧ y = p*t ∧ 4*X+k = p+4*t*k ∧
    0 < X ∧ X < x ∧ x < y ∧ y < Y ∧ Y < z ∧ z < Z ∧
    ¬p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ ¬p ∣ X ∧ ¬p ∣ Y ∧ p ∣ Z ∧
    4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) ∧
    4 / (p : ℚ) = 1 / (X : ℚ) + 1 / (Y : ℚ) + 1 / (Z : ℚ) ∧
    S = {X,x,y,Y,z,Z}

/-- The prime construction uses scale 1. -/
abbrev FractionPair (p B : ℕ) := ScaledFractionPair p B 1

theorem DenominatorPair.fractions {p B : ℕ} {S : Finset ℕ}
    (pair : DenominatorPair p B S) (hp : 0 < p) : FractionPair p B S := by
  obtain ⟨t,x,y,z,X,Y,Z,late,ey,eX,pos,a,b,c,d,e,hx,hy,hz,hX,hY,hZ,ii,i,es⟩ := pair
  exact ⟨t,x,y,z,X,Y,Z,late,ey,by simpa using eX,pos,a,b,c,d,e,hx,hy,hz,hX,hY,hZ,
    (fractions_iff hp (by omega) (by omega) (by omega)).mpr ii,
    (fractions_iff hp pos (by omega) (by omega)).mpr i,es⟩

/-- The delay and the entire family of linked pairs, counted without repetition. -/
@[expose] def PairedProperty (p B K : ℕ) : Prop :=
  p % 840 = 1 ∧ LateMultiples p B ∧
  ∃ S : Fin K → Finset ℕ, (∀ i, FractionPair p B (S i)) ∧
    (Finset.univ.biUnion S).card = 6*K

/-- These congruences survive taking arbitrary products of the chosen primes. -/
@[expose] def DelayResidues (p B : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ B → p % (4*j-1) = 1

/-- For each B,K a whole reduced arithmetic progression works above a fixed threshold. -/
theorem paired_fractions_in_progression (B K : ℕ) :
    ∃ a M C : ℕ, 0 < M ∧ a.Coprime M ∧
      ∀ p : ℕ, p.Prime → C < p → p ≡ a [MOD M] → DelayResidues p B ∧ PairedProperty p B K := by
  obtain ⟨a,M,C,pos,co,all⟩ := six_per_pair_progression B K
  refine ⟨a,M,C,pos,co,?_⟩
  intro p hp large eq
  obtain ⟨rem,residues,miss,S,pairs,count⟩ := all p hp large eq
  refine ⟨residues,rem,?_,S,fun i => (pairs i).fractions hp.pos,count⟩
  intro x t u hx ht hu hit
  constructor
  · by_contra! le
    exact miss t ht le (split_of_two_multiples hp hx ht hu hit)
  · by_contra! le
    rw [add_right_comm] at hit
    exact miss u hu le (split_of_two_multiples hp hx hu ht hit)

/-- For any B and K, infinitely many primes 1 mod 840 have both indices
larger than B in every two-multiple solution and have K disjoint pairs. -/
theorem infinitely_many_paired_primes (B K : ℕ) :
    Set.Infinite {p : ℕ | p.Prime ∧ PairedProperty p B K} := by
  obtain ⟨a,M,C,pos,co,all⟩ := paired_fractions_in_progression B K
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,gt,hp,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (max N C)
    (Nat.ne_of_gt pos) co
  exact ⟨p,⟨hp,(all p hp (by omega) hpm).2⟩,by omega⟩

end ErdosStraus
