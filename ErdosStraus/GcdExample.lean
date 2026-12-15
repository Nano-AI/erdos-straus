module

public import ErdosStraus.GcdProfile
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Prime.Lemmas

/-!
At p = 3361, the two Type II solutions up to permutation have gcd 29
and 5. Type I is excluded from square gcd by the general Jacobi sign.
The search below checks only a necessary divisor condition on (x,t).
Its completeness follows from Double.smaller, independently of the
size of the largest denominator.
-/

public section
namespace ErdosStraus.GcdExample
open Coordinate

theorem prime : Nat.Prime 3361 := by norm_num

private def test (x t : ℕ) : Bool :=
  let q := 4*x-3361
  decide (x < q*t → q*t-x ∣ t^2 → x = 841 ∧ t = 290 ∨ x = 850 ∧ t = 25)

private def row (x : ℕ) : Bool :=
  (List.range (2*x/(4*x-3361)+1)).all (test x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rows : (List.range 840).all (fun i => row (841+i)) = true := by
  decide +kernel

variable {x y z t u : ℕ}

/-- Type II, with the two multiples in increasing order. -/
theorem two_cases (sol : Represents 3361 x (3361*t) (3361*u)) (le : t ≤ u) :
    (x = 841 ∧ t = 290 ∧ u = 8410) ∨ (x = 850 ∧ t = 25 ∧ u = 170) := by
  let q := 4*x-3361
  have shift : 4*x = 3361+q := by
    have := sol.occurs.lower prime.pos
    unfold q
    omega
  obtain ⟨s⟩ := Double.exists_of_rep prime sol shift
  have small := s.smaller le
  have hq := s.hq
  have lo := s.ht
  have up := Nat.le_mul_of_pos_right q lo
  have range : x-841 ∈ List.range 840 := List.mem_range.mpr (by omega)
  have hx : row x = true := by
    have h := List.all_eq_true.mp rows (x-841) range
    rwa [show 841+(x-841) = x by omega] at h
  have ht : t ∈ List.range (2*x/q+1) := by
    apply List.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact small)
  have ok := List.all_eq_true.mp hx t ht
  have dn := s.hd
  have off := s.off
  have div : q*t-x ∣ t^2 := ⟨s.m,by rw [off,Nat.add_sub_cancel_left,s.product]⟩
  have lt : x < q*t := by omega
  have r := of_decide_eq_true ok lt div
  have bal := s.balance
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    exact ⟨rfl,rfl,by norm_num [q] at bal; omega⟩
  · right
    exact ⟨rfl,rfl,by norm_num [q] at bal; omega⟩

private theorem two_oriented (sol : Represents 3361 x (3361*t) (3361*u)) :
    Nat.gcd x (Nat.gcd (3361*t) (3361*u)) = 5 ∨
    Nat.gcd x (Nat.gcd (3361*t) (3361*u)) = 29 := by
  rcases le_total t u with h|h
  · rcases two_cases sol h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  · rcases two_cases sol.flip h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

/-- At least two denominators are multiples of 3361. For a solution,
all three being multiples is already excluded by Represents.not_three. -/
@[expose] def Two (x y z : ℕ) : Prop :=
  (3361 ∣ y ∧ 3361 ∣ z) ∨ (3361 ∣ z ∧ 3361 ∣ x) ∨ (3361 ∣ x ∧ 3361 ∣ y)

/-- The gcd of the actual denominators, in arbitrary order. -/
theorem two_gcd (sol : Represents 3361 x y z) (h : Two x y z) :
    Nat.gcd x (Nat.gcd y z) = 5 ∨ Nat.gcd x (Nat.gcd y z) = 29 := by
  rcases h with ⟨⟨t,rfl⟩,⟨u,rfl⟩⟩|⟨⟨t,rfl⟩,⟨u,rfl⟩⟩|⟨⟨t,rfl⟩,⟨u,rfl⟩⟩
  · exact two_oriented sol
  · rw [Nat.gcd_comm (3361*u),Nat.gcd_assoc]
    exact two_oriented sol.rotate
  · rw [← Nat.gcd_assoc,Nat.gcd_comm _ z]
    exact two_oriented sol.rotate.rotate

/-- Both gcds occur. -/
theorem two_iff {g : ℕ} :
    (∃ x y z, Represents 3361 x y z ∧ Two x y z ∧
      Nat.gcd x (Nat.gcd y z) = g) ↔ g = 5 ∨ g = 29 := by
  constructor
  · rintro ⟨x,y,z,sol,h,rfl⟩
    exact two_gcd sol h
  · rintro (rfl|rfl)
    · exact ⟨850,3361*25,3361*170,by unfold Represents; decide,
        .inl ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩,by decide⟩
    · exact ⟨841,3361*290,3361*8410,by unfold Represents; decide,
        .inl ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩,by decide⟩

/-- Type I occurs as well. -/
theorem one_example : Represents 3361 31065723 936 8216 ∧
    3361 ∣ 31065723 ∧ ¬3361 ∣ 936 ∧ ¬3361 ∣ 8216 ∧
    Nat.gcd 31065723 (Nat.gcd 936 8216) = 13 := by
  unfold Represents
  decide

/-- No ordering of any representation of 4/3361 by three positive
unit fractions gives a perfect square as common gcd. -/
theorem nonsquare (sol : Represents 3361 x y z) :
    ¬IsSquare (Nat.gcd x (Nat.gcd y z)) := by
  by_cases h : Two x y z
  · rcases two_gcd sol h with g|g
    · rw [g]; exact (Nat.prime_iff.mp (by norm_num : Nat.Prime 5)).not_isSquare
    · rw [g]; exact (Nat.prime_iff.mp (by norm_num : Nat.Prime 29)).not_isSquare
  rcases sol.some_multiple prime (by decide) with dx|dy|dz
  · have ny : ¬3361 ∣ y := fun hy => h (.inr (.inr ⟨dx,hy⟩))
    have nz : ¬3361 ∣ z := fun hz => h (.inr (.inl ⟨hz,dx⟩))
    obtain ⟨t,rfl⟩ := dx
    exact GcdProfile.one_nonsquare prime (by decide) sol ny nz
  · have nz : ¬3361 ∣ z := fun hz => h (.inl ⟨dy,hz⟩)
    have nx : ¬3361 ∣ x := fun hx => h (.inr (.inr ⟨hx,dy⟩))
    obtain ⟨t,rfl⟩ := dy
    rw [Nat.gcd_comm x,Nat.gcd_assoc]
    exact GcdProfile.one_nonsquare prime (by decide) sol.rotate nz nx
  · have nx : ¬3361 ∣ x := fun hx => h (.inr (.inl ⟨dz,hx⟩))
    have ny : ¬3361 ∣ y := fun hy => h (.inl ⟨hy,dz⟩)
    obtain ⟨t,rfl⟩ := dz
    rw [← Nat.gcd_assoc,Nat.gcd_comm _ (3361*t)]
    exact GcdProfile.one_nonsquare prime (by decide) sol.rotate.rotate nx ny

end ErdosStraus.GcdExample
