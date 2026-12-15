module

public import ErdosStraus.Placement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Mixed products. Orient both factorizations of t increasingly, and put
the pair with smaller first factor first, regardless of which type it
came from. The equation hk = 1 + Lt follows by eliminating p. We count
the larger set allowing every L ≥ 4 and drop both sign conditions.
-/
public section
namespace ErdosStraus.Mixed
open Placement

@[ext] structure Row where
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  a : ℕ
  f : ℕ
  h : ℕ
  k : ℕ
  L : ℕ
  left : Shape a b c
  right : Shape f d e
  bc : b ≤ c
  de : d ≤ e
  bd : b < d
  common : b*c = d*e
  first : b+c = a*h
  second : d+e = f*k
  coeff : 4 ≤ L
  rel : h*k = 1+L*(b*c)

namespace Row
variable (r : Row)

abbrev t := r.b*r.c
abbrev A := r.a*r.f
abbrev U := r.b*r.d
abbrev V := r.t+r.b^2+r.d^2

theorem pt : 0 < r.t := Nat.mul_pos r.left.pb r.left.pc
theorem pA : 0 < r.A := Nat.mul_pos r.left.pa r.right.pa
theorem pU : 0 < r.U := Nat.mul_pos r.left.pb r.right.pb
theorem ph : 0 < r.h := (r.left.small r.first).1
theorem pk : 0 < r.k := (r.right.small r.second).1
theorem pL : 0 < r.L := lt_of_lt_of_le (by decide) r.coeff

theorem db : r.d ∣ r.t := ⟨r.e,r.common⟩
theorem b_sq : r.b^2 ≤ r.t := by
  rw [pow_two]
  exact Nat.mul_le_mul_left _ r.bc

theorem d_sq : r.d^2 ≤ r.t := by
  unfold t
  rw [r.common,pow_two]
  exact Nat.mul_le_mul_left _ r.de

theorem A_co : r.A.Coprime r.t := by
  apply Nat.Coprime.mul_left
  · exact Nat.coprime_mul_iff_right.mpr r.left.pairwise
  · unfold t
    rw [r.common]
    exact Nat.coprime_mul_iff_right.mpr r.right.pairwise

theorem prod : r.A*(1+r.L*r.t) = (r.b+r.c)*(r.d+r.e) := by
  unfold t A
  rw [r.first,r.second,← r.rel]; ring

theorem small : r.A*r.L*r.U < 4*r.t := by
  have x : r.b+r.c ≤ 2*r.c := by have := r.bc; omega
  have y : r.d+r.e ≤ 2*r.e := by have := r.de; omega
  apply lt_of_mul_lt_mul_right' (a := r.t)
  calc
    _ = (r.A*(r.L*r.t))*r.U := by ring
    _ < (r.A*(1+r.L*r.t))*r.U := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left (by decide)) r.pA) r.pU
    _ = ((r.b+r.c)*(r.d+r.e))*r.U := by rw [r.prod]
    _ ≤ (2*r.c*(2*r.e))*r.U := Nat.mul_le_mul_right _ (Nat.mul_le_mul x y)
    _ = 4*r.t*(r.d*r.e) := by unfold U t; ring
    _ = _ := by rw [← r.common]

theorem below : r.A*r.U < r.t := by
  have le : 4*(r.A*r.U) ≤ r.A*r.L*r.U := by
    rw [show 4*(r.A*r.U) = r.A*4*r.U by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r.coeff)
  exact lt_of_mul_lt_mul_left' (le.trans_lt r.small)

/-- Clear both small factors in the product identity. -/
theorem expand :
    r.A*r.U + r.A*r.L*r.U*r.t = r.U^2 + r.V*r.t := by
  calc
    _ = (r.A*(1+r.L*r.t))*r.U := by ring
    _ = ((r.b+r.c)*(r.d+r.e))*r.U := by rw [r.prod]
    _ = r.U^2 + (r.b*r.c)*(r.d*r.e) + r.b^2*(r.d*r.e) + r.d^2*(r.b*r.c) := by
      unfold U; ring
    _ = _ := by rw [← r.common]; unfold V t; ring

/-- The case A=bd would put d>1 in both A and t. -/
theorem different : r.A ≠ r.U := by
  intro e
  have h := r.A_co
  have da : r.d ∣ r.A := by rw [e]; exact dvd_mul_left _ _
  have eq := Nat.eq_one_of_dvd_one (show r.d ∣ 1 by
    rw [← h.gcd_eq_one]; exact Nat.dvd_gcd da r.db)
  have := r.left.pb
  have := r.bd
  omega

theorem gap : r.V < r.A*r.L*r.U := by
  have ex := r.expand
  by_contra! le
  rcases lt_or_eq_of_le le with lt | eq
  · have cmp := Nat.mul_le_mul_right r.t (show r.A*r.L*r.U+1 ≤ r.V from lt)
    rw [add_mul,one_mul] at cmp
    have := r.below
    omega
  · rw [eq] at ex
    have h : r.A*r.U = r.U^2 := by omega
    rw [pow_two] at h
    exact r.different (Nat.eq_of_mul_eq_mul_right r.pU h)

abbrev j := r.A*r.L*r.U-r.V

theorem pj : 0 < r.j := Nat.sub_pos_of_lt r.gap

theorem j_eq : r.A*r.L*r.U = r.t+r.b^2+r.d^2+r.j :=
  (Nat.add_sub_of_le r.gap.le).symm

theorem jt : r.j*r.t+r.A*r.U = r.U^2 := by
  have ex := r.expand
  have e : r.A*r.L*r.U = r.V+r.j := r.j_eq
  rw [e,add_mul] at ex
  omega

theorem j_lt : r.j < r.b^2 := by
  apply lt_of_mul_lt_mul_right' (a := r.t)
  have h := Nat.mul_pos r.pA r.pU
  calc
    _ < r.U^2 := by rw [← r.jt]; omega
    _ = r.b^2*r.d^2 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ r.d_sq

theorem d_div : r.d ∣ r.b^2+r.j := by
  apply (Nat.dvd_add_iff_right (dvd_add r.db (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)))).mpr
  rw [show r.t+r.d^2+(r.b^2+r.j) = r.t+r.b^2+r.d^2+r.j by ring,← r.j_eq]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem factor : (r.b^2+r.j)*(r.d^2+r.j) = r.A*r.U*(r.j*r.L+1) := by
  calc
    _ = r.U^2+r.j*(r.b^2+r.d^2+r.j) := by unfold U; ring
    _ = r.A*r.U+r.j*(r.t+r.b^2+r.d^2+r.j) := by rw [← r.jt]; ring
    _ = _ := by rw [← r.j_eq]; ring

theorem A_div : r.A ∣ (r.b^2+r.j)*(r.d^2+r.j) := by
  rw [r.factor]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem h_div : r.h ∣ r.L*r.b^2-1 := by
  have dv : r.h ∣ r.L*r.b*(r.b+r.c) := by
    rw [r.first]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have lt : 1 ≤ r.L*r.b^2 :=
    Nat.mul_pos r.pL (pow_pos r.left.pb _)
  apply (Nat.dvd_add_iff_right (dvd_mul_right r.h r.k)).mpr
  rw [r.rel,show 1+r.L*(r.b*r.c)+(r.L*r.b^2-1) =
    r.L*r.b^2-1+1+r.L*(r.b*r.c) by omega,Nat.sub_add_cancel lt]
  convert dv using 1
  ring

end Row
end ErdosStraus.Mixed
