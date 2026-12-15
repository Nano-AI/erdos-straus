import ErdosStraus.PairedCount
import ErdosStraus.TypeIIWindow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Extract distinct successful indices and disjoint rows directly from
`six_per_pair_after_misses`, then specialize to a billion failed indices. -/
namespace ErdosStraus.PairedCheck
open Finset

-- The middle multiple in a row really does give a successful split.
private theorem read_row {p B : ℕ} {s : Finset ℕ}
    (hp : p.Prime) (rem : p % 840 = 1) (row : DenominatorPair p B s) :
    s.card = 6 ∧ ∃ t, B < t ∧ PairedAt p t ∧ p*t ∈ s := by
  obtain ⟨t,x,y,z,X,Y,Z,late,rfl,first,pos,a,b,c,d,e,_,_,dz,nX,nY,dZ,ii,i,rfl⟩ := row
  obtain ⟨w,rfl⟩ := dz
  have tw : t < w := Nat.lt_of_mul_lt_mul_left (c.trans d)
  obtain ⟨_,_,_,_,hit,_⟩ :=
    typeII_indices hp (by omega) (pos.trans a) (by omega) b tw ii
  refine ⟨?_,t,late,⟨hit,X,Y,Z,first,pos,?_,d.trans e,nX,nY,dZ,i⟩,by simp⟩
  · repeat' rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
    rfl
  · exact (a.trans b).trans c

-- Equality in the union bound forces each row to avoid all the others.
private theorem disjoint_rows {K : ℕ} {S : Fin K → Finset ℕ}
    (size : ∀ i, (S i).card = 6) (total : (univ.biUnion S).card = 6*K) :
    Pairwise fun i j => Disjoint (S i) (S j) := by
  intro i j ne
  have sum : (∑ k, (S k).card) = 6*K := by
    rw [sum_const_nat (fun k _ => size k),card_univ,Fintype.card_fin,Nat.mul_comm]
  have h : Disjoint (S i) ((univ.erase i).biUnion S) := by
    apply card_union_eq_card_add_card.mp
    refine le_antisymm (card_union_le _ _) ?_
    rw [← biUnion_insert,insert_erase (mem_univ i),total,← sum,
      ← add_sum_erase _ _ (mem_univ i)]
    exact Nat.add_le_add_left card_biUnion_le _
  exact disjoint_left.mpr fun _ u v =>
    disjoint_left.mp h u (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ j⟩,v⟩)

/-- Arbitrarily large primes with a billion initial misses and half a million
distinct later paired hits. The failed divisor test is written out explicitly. -/
theorem billion_misses (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 840 = 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ 1_000_000_000 → ∀ d : ℕ, d ∣ j^2 → ¬ (4*j-1) ∣ p+4*d) ∧
      ∃ (t : Fin 500_000 → ℕ) (S : Fin 500_000 → Finset ℕ),
        Function.Injective t ∧
        (∀ i, 1_000_000_000 < t i ∧ PairedAt p (t i) ∧ p*t i ∈ S i ∧
          DenominatorPair p 1_000_000_000 (S i)) ∧
        (Pairwise fun i j => Disjoint (S i) (S j)) ∧
        (univ.biUnion S).card = 3_000_000 := by
  obtain ⟨p,hp,gt,rem,miss,S,rows,total⟩ :=
    six_per_pair_after_misses 1_000_000_000 500_000 N
  have facts := fun i => read_row hp rem (rows i)
  have sep := disjoint_rows (fun i => (facts i).1) total
  obtain ⟨t,ht⟩ := Classical.axiomOfChoice fun i => (facts i).2
  refine ⟨p,hp,gt,rem,?_,t,S,?_,fun i => ⟨(ht i).1,(ht i).2.1,(ht i).2.2,rows i⟩,sep,total⟩
  · rintro j pos le d ⟨m,eq⟩ test
    exact miss j pos le ⟨d,m,eq.symm,test⟩
  · intro i j eq
    by_contra ne
    exact disjoint_left.mp (sep ne) (ht i).2.2 (by rw [eq]; exact (ht j).2.2)

#print axioms many_paired_after_misses
#print axioms six_per_pair_after_misses
#print axioms billion_misses
end ErdosStraus.PairedCheck
