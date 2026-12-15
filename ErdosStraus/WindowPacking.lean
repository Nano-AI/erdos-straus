module

public import ErdosStraus.WindowDisjoint
public import ErdosStraus.WindowUnique
public import ErdosStraus.WindowFresh
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-! Counting all denominators of a matching of product rows and a
family of split rows with different indices, simultaneously. -/
public section
namespace ErdosStraus.Window
open Finset
open scoped Classical
variable {p T : ℕ}

/-- Package the division-free equations for a split without choosing
a preferred divisor of the square of the index. -/
structure Second (p : ℕ) where
  s : ℕ
  x : ℕ
  Z : ℕ
  valid : SplitPoint p s x Z

@[expose] def Second.terms (t : Second p) : Finset ℕ := {t.x,p*t.s,p*t.Z}

private theorem card_three {x y z : ℕ} (a : x < y) (b : y < z) :
    ({x,y,z} : Finset ℕ).card = 3 := by
  repeat' rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
  rfl

variable {I J : Type}
@[expose] def denominators (f : I → Point p) (g : J → Second p) :
    I ⊕ J → Finset ℕ := Sum.elim (fun i => (f i).terms) (fun j => (g j).terms)

/-- All bounds are on the integer row parameters. No bound on the
actual denominators y or z and no estimate for primes is assumed. -/
theorem count_disjoint [Fintype I] [Fintype J] (hp : p.Prime) (large : 16*T^3 < p)
    (f : I → Point p) (g : J → Second p)
    (dw : ∀ i, (f i).w ≤ T) (dd : ∀ i, (f i).d ≤ T)
    (ds : ∀ j, (g j).s ≤ T)
    (left : Function.Injective fun i => (f i).w)
    (right : Function.Injective fun i => (f i).v)
    (indices : Function.Injective fun j => (g j).s) :
    (univ.biUnion (denominators f g)).card = 3*(Fintype.card I+Fintype.card J) := by
  have lt : 16*T < p := lt_of_le_of_lt
    (Nat.mul_le_mul_left 16 (Nat.le_self_pow (by decide : 3 ≠ 0) T)) large
  have sq : T^2 ≤ T^3 := by
    by_cases e : T = 0
    · simp [e]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero e) (by decide)
  have bd (i) : 16*(f i).d < p := lt_of_le_of_lt (Nat.mul_le_mul_left _ (dd i)) lt
  have cross (i j) : (f i).w*(f j).d < p := by
    have h := Nat.mul_le_mul (dw i) (dd j)
    rw [← pow_two] at h
    omega
  have splitBd (j) : 4*(g j).s^2 < p := by
    have := Nat.pow_le_pow_left (ds j) 2
    omega
  have both (i j) : Disjoint (f i).terms (g j).terms := by
    apply Point.cross _ (g j).valid hp (splitBd j) (bd i)
    have h := Nat.mul_le_mul (show 4*(g j).s-1 ≤ 4*T by have := ds j; omega) (dw i)
    rw [mul_assoc,← pow_two] at h
    omega
  have dis : (↑(univ : Finset (I ⊕ J)) : Set (I ⊕ J)).PairwiseDisjoint
      (denominators f g) := by
    rintro (i|i) _ (j|j) _ ne
    · exact (f i).disjoint (f j) hp (bd i) (bd j) (cross i j) (cross j i)
        (fun h => ne (congrArg Sum.inl (left h))) (fun h => ne (congrArg Sum.inl (right h)))
    · exact both i j
    · exact (both j i).symm
    · exact splits_disjoint (g i).valid (g j).valid
        (fun h => ne (congrArg Sum.inr (indices h))) (ds i) (ds j) (by omega)
  have cards (k : I ⊕ J) : (denominators f g k).card = 3 := by
    rcases k with i|j
    · have tr := (f i).triple hp
      exact card_three tr.2.1 tr.2.2.1
    · obtain ⟨a,b,_,c⟩ := split_point_ranges (g j).valid le_rfl (splitBd j)
      exact card_three (lt_of_lt_of_le a b) c
  rw [card_biUnion dis,sum_congr rfl (fun i _ => cards i)]
  simp [mul_comm]

end ErdosStraus.Window
