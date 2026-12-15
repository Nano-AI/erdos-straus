module

public import ErdosStraus.PairedFamily
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Count the unscaled denominators in the two families together. -/
public section
namespace ErdosStraus
open Finset

/-- S is the set of denominators of a Type II and a Type I solution.
Both the middle multiple p*t and the first term (p−1)/4+t use t > B. -/
@[expose] def DenominatorPair (p B : ℕ) (S : Finset ℕ) : Prop :=
  ∃ t x y z X Y Z : ℕ, B < t ∧ y = p*t ∧ 4*X+1 = p+4*t ∧
    0 < X ∧ X < x ∧ x < y ∧ y < Y ∧ Y < z ∧ z < Z ∧
    ¬p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ ¬p ∣ X ∧ ¬p ∣ Y ∧ p ∣ Z ∧
    4*x*y*z = p*(y*z+x*z+x*y) ∧ 4*X*Y*Z = p*(Y*Z+X*Z+X*Y) ∧
    S = {X,x,y,Y,z,Z}

private theorem pair_card {p B : ℕ} {S : Finset ℕ} (h : DenominatorPair p B S) :
    S.card = 6 := by
  obtain ⟨_,x,y,z,X,Y,Z,_,_,_,_,a,b,c,d,e,_,_,_,_,_,_,_,_,rfl⟩ := h
  repeat' rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
  rfl

set_option maxHeartbeats 800000 in
private theorem unscale_pair {p B t b T : ℕ} (prime : p.Prime) (rem : p%24 = 1)
    (sm : 4*T^2 < p) (late : B < t) (le : 4*t-1 ≤ T) (mod : (4*t-1)%24 = 23)
    (factor : (4*t-1)*b = 3*p+2) :
    ∃ S, DenominatorPair p B S ∧ S.image (24 * ·) = PairedRanges.row p (4*t-1) b := by
  let q := 4*t-1
  let d := (q+1)/24
  let k := p/24
  have eq : 24*d = q+1 := by unfold d q; omega
  have pk : p = 24*k+1 := by unfold k; omega
  have qp : q < p := by
    have := Nat.pow_le_pow_right (by omega : 0 < T) (show 1 ≤ 2 by decide)
    rw [pow_one] at this
    unfold q; omega
  have pos : 0 < d := by omega
  have f : q*b = 3*p+2 := factor
  have ord := PairedRanges.cross sm (show 23 ≤ q by unfold q; omega) le f
    (show 23 ≤ q by unfold q; omega) le f
  obtain ⟨u,v,w,r,s,h⟩ := PairedRanges.scaled eq f pk
  rw [u,v,w,r,s,h] at ord
  obtain ⟨⟨hx,lt,_,_,_,dy,dz,ii⟩,⟨hX,_,_,nX,nY,dZ,i⟩⟩ :=
    paired_formulas (b := b) prime (by decide : 0 < 2) (by decide : 0 < 3) pos qp
      (by omega) (by rw [mul_comm p]; exact f.symm) (by omega : p = 4*(2*3*k)+1)
  refine ⟨{2*3*(d+k),2*b*d,p*(2*3*d),2*b*(d+k),p*(b*3*d),p*(b*3*(d+k))},
    ⟨t,_,_,_,_,_,_,late,?_,?_,hX,?_,?_,?_,?_,?_,Nat.not_dvd_of_pos_of_lt hx lt,
      dy,dz,nX,nY,dZ,ii,i,rfl⟩,?_⟩
  · rw [show 2*3*d = t by unfold q at eq; omega]
  · unfold q at eq; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · change _ = PairedRanges.row p q b
    simp only [image_insert,image_singleton,PairedRanges.row,u,v,w,r,s,h]

/-- Any K increasing divisors of 3p+2 with the right residues suffice.
They can be chosen separately for each p. No common progression is required. -/
theorem pairs_of_divisors {p B K Q : ℕ} (hp : p.Prime) (rem : p % 24 = 1)
    (big : 4*Q^2 < p) (q : Fin K → ℕ) (inc : StrictMono q)
    (good : ∀ i, 4*B < q i ∧ q i ≤ Q ∧ q i % 24 = 23 ∧ q i ∣ 3*p+2) :
    ∃ S : Fin K → Finset ℕ, (∀ i, DenominatorPair p B (S i)) ∧
      (univ.biUnion S).card = 6*K := by
  have facts (i : Fin K) : ∃ b, q i*b = 3*p+2 := by
    obtain ⟨b,hb⟩ := (good i).2.2.2
    exact ⟨b,hb.symm⟩
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice facts
  have pairs (i : Fin K) : ∃ S, DenominatorPair p B S ∧
      S.image (24 * ·) = PairedRanges.row p (q i) (b i) := by
    obtain ⟨lo,hi,mod,_⟩ := good i
    let t := (q i+1)/4
    have eq : 4*t-1 = q i := by unfold t; omega
    rw [← eq]
    exact unscale_pair hp rem big (by unfold t; omega) (by omega) (by rw [eq,mod])
      (by rw [eq,hb])
  obtain ⟨S,hS⟩ := Classical.axiomOfChoice pairs
  refine ⟨S,fun i => (hS i).1,?_⟩
  have sep (i j : Fin K) (lt : i < j) :
      Disjoint (PairedRanges.row p (q i) (b i)) (PairedRanges.row p (q j) (b j)) := by
    obtain ⟨_,li,mi,_⟩ := good i
    obtain ⟨_,lj,mj,_⟩ := good j
    exact PairedRanges.rows_disjoint big (by omega) li (hb i) (by omega) lj (hb j) (inc lt)
  have dis : (↑(univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint S := by
    intro i _ j _ ne
    have scaled := (lt_or_gt_of_ne ne).elim (sep i j) (fun h => (sep j i h).symm)
    rw [← (hS i).2,← (hS j).2] at scaled
    exact disjoint_left.mpr fun _ a b => disjoint_left.mp scaled
      (mem_image_of_mem _ a) (mem_image_of_mem _ b)
  rw [card_biUnion dis,sum_congr rfl (fun i _ => pair_card (hS i).1)]
  simp [mul_comm]

/-- A single progression supplies whole collections of disjoint pairs. -/
theorem six_per_pair_progression (B K : ℕ) :
    ∃ a M C : ℕ, 0 < M ∧ a.Coprime M ∧
      ∀ p : ℕ, p.Prime → C < p → p ≡ a [MOD M] → p%840 = 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ B → p % (4*j-1) = 1) ∧
      (∀ j : ℕ, 0 < j → j ≤ B → ¬ SplitHit p j) ∧
      ∃ S : Fin K → Finset ℕ, (∀ i, DenominatorPair p B (S i)) ∧
        (univ.biUnion S).card = 6*K := by
  obtain ⟨a,M,T,pos,co,all⟩ := paired_progression B K
  refine ⟨a,M,4*T^3,pos,co,?_⟩
  intro p hp big eq
  obtain ⟨rem,residues,miss,t,b,inc,f,_⟩ := all p hp big eq
  have sq : T^2 ≤ T^3 := by
    by_cases h : T = 0
    · simp [h]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  have sm : 4*T^2 < p := lt_of_le_of_lt (Nat.mul_le_mul_left 4 sq) big
  refine ⟨rem,residues,miss,pairs_of_divisors hp (by omega) sm (fun i => 4*t i-1) ?_ ?_⟩
  · intro i j lt
    have := inc lt
    obtain ⟨h,_,_,_,_⟩ := f i
    dsimp; omega
  · intro i
    obtain ⟨late,le,_,mo,eq⟩ := f i
    exact ⟨by omega,le,mo,⟨b i,eq.symm⟩⟩

/-- Arbitrarily late first split and arbitrarily many pairs with exactly
6*K distinct positive denominators across the entire collection. -/
theorem six_per_pair_after_misses (B K N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ B → ¬ SplitHit p j) ∧
      ∃ S : Fin K → Finset ℕ, (∀ i, DenominatorPair p B (S i)) ∧
        (univ.biUnion S).card = 6*K := by
  obtain ⟨a,M,C,pos,co,all⟩ := six_per_pair_progression B K
  obtain ⟨p,gt,hp,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (max N C)
    (Nat.ne_of_gt pos) co
  obtain ⟨rem,_,rest⟩ := all p hp (by omega) hpm
  exact ⟨p,hp,by omega,rem,rest⟩

end ErdosStraus
