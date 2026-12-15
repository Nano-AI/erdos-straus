module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An integral Vieta descent. The divisibility L ∣ X² survives each
step since the sum of adjacent coordinates is always a multiple of L.
The lower bound on such squares will come from a single Jacobi sign.
-/
public section
namespace ErdosStraus.Coordinate.Vieta

/-- All variables are ordinary integers on the scaled conic. -/
structure Params where
  H : ℤ
  L : ℤ
  A : ℤ
  B : ℤ
  C : ℤ
  R : ℤ
  height : 4 ≤ H
  pos : 1 ≤ A
  lo : -H ≤ B
  hi : B ≤ H
  cp : 1 ≤ C
  cle : C ≤ H
  slope : A ≤ R
  big : 4*H < L
  gap : ∀ x : ℤ, x ≠ 0 → L ∣ x^2 → 4*H*L < x^2

namespace Params
variable (d : Params) {X Y V W : ℤ}

@[expose] def F (X Y : ℤ) :=
  (X+Y)^2 - d.B*d.L*(X+Y) + d.A*d.C*d.L^2 - d.R*d.L*X*Y

theorem large (pos : 0 < X) (dv : d.L ∣ X^2) : 4*d.H < X := by
  have := d.height
  have := d.big
  have gap := d.gap X pos.ne' dv
  by_contra! le
  nlinarith only [gap, mul_le_mul_of_nonneg_left le pos.le,
    mul_le_mul_of_nonneg_left (show X ≤ d.L by omega) (show 0 ≤ 4*d.H by omega)]

theorem diagonal (pos : 0 < X) (dv : d.L ∣ X^2) : d.F X X < 0 := by
  have := d.height
  have := d.big
  have := d.pos
  have := d.cp
  have lp : 0 < d.L := by omega
  have h := d.large pos dv
  have g := d.gap X pos.ne' dv
  have s : 4*d.C*d.L < X^2 := (mul_le_mul_of_nonneg_right
    (show 4*d.C ≤ 4*d.H by have := d.cle; omega) lp.le).trans_lt g
  unfold F
  nlinarith only [
    mul_le_mul_of_nonneg_right (show 16 ≤ d.L by omega) (sq_nonneg X),
    mul_le_mul_of_nonneg_right d.lo (show 0 ≤ d.L*X by positivity),
    mul_le_mul_of_nonneg_right h.le (show 0 ≤ d.L*X by positivity),
    mul_lt_mul_of_pos_left s (show 0 < d.A*d.L by positivity),
    mul_le_mul_of_nonneg_right d.slope (show 0 ≤ d.L*X^2 by positivity),
    mul_le_mul_of_nonneg_right d.pos (show 0 ≤ d.L*X^2 by positivity)]

theorem negative (pos : 0 < X) (dv : d.L ∣ X^2)
    (neg : W < 0) (dw : d.L ∣ W^2) : 0 < d.F X W := by
  have a := d.large pos dv
  have b := d.large (neg_pos.mpr neg) (by rwa [neg_sq])
  have := d.height
  have := d.big
  have := d.pos
  have := d.cp
  have lp : 0 < d.L := by omega
  have t : d.B*(X+W) ≤ d.R*X*(-W) := by
    nlinarith only [
      mul_le_mul_of_nonneg_right (show 2*d.B ≤ -W by have := d.hi; omega) pos.le,
      mul_le_mul_of_nonneg_right (show -2*d.B ≤ X by have := d.lo; omega) (neg_nonneg.mpr neg.le),
      mul_le_mul_of_nonneg_right (show 1 ≤ d.R by have := d.slope; omega)
        (show 0 ≤ X*(-W) by have := neg_pos.mpr neg; positivity)]
  unfold F
  nlinarith only [sq_nonneg (X+W),mul_le_mul_of_nonneg_right t lp.le,
    show 0 < d.A*d.C*d.L^2 by positivity]

theorem other_square (dv : d.L ∣ X^2) (eq : X+Y = d.L*V) : d.L ∣ Y^2 := by
  have f : Y^2 = (Y-X)*(d.L*V)+X^2 := by rw [← eq]; ring
  rw [f]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) dv

/-- At a terminal point the two roots V and B−V have product AC.
One satisfies a congruence modulo R L, and both original coordinates
are multiples of L. We recover this divisibility on the way back up. -/
theorem descent {X Y V : ℤ} (pos : 0 < X) (ord : X ≤ Y) (dv : d.L ∣ X^2)
    (eq : X+Y = d.L*V) (con : d.F X Y = 0) :
    d.L ∣ X ∧ ∃ t : ℤ, 0 < t ∧ t*(d.B-t) = d.A*d.C ∧ d.R*d.L ∣ t+V-d.B := by
  have := d.height
  have := d.big
  have := d.pos
  have := d.cp
  have lp : 0 < d.L := by omega
  let W := d.R*d.L*X + d.B*d.L - 2*X - Y
  let U := d.R*X+d.B-V
  have add : W+X = d.L*U := by unfold W U; linear_combination -eq
  have dw := d.other_square dv (show X+W = d.L*U by rw [add_comm,add])
  have next : d.F W X = 0 := by
    unfold W F at *
    linear_combination con
  have non : 0 ≤ W := by
    by_contra! neg
    have f := d.negative pos dv neg dw
    have z : d.F X W = d.F W X := by unfold F; ring
    omega
  have less : W < X := by
    have f : d.F X X = (X-Y)*(X-W) := by
      unfold F at *
      unfold W
      linear_combination con
    have a := d.diagonal pos dv
    by_contra! bad
    have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ord) (sub_nonpos.mpr bad)
    omega
  rcases non.eq_or_lt with zero | positive
  · have sum : X = d.L*U := by omega
    have up : 0 < U := pos_of_mul_pos_right (by rw [← sum]; exact pos) lp.le
    have prod : U*(d.B-U) = d.A*d.C := by
      apply mul_left_cancel₀ (pow_ne_zero 2 lp.ne')
      unfold F at next
      rw [← zero,sum] at next
      linear_combination -next
    refine ⟨⟨U,sum⟩,U,up,prod,U,?_⟩
    have defU : U = d.R*X+d.B-V := rfl
    linear_combination defU + d.R*sum
  · obtain ⟨⟨l,hl⟩,t,pt,prod,⟨z,hz⟩⟩ := descent positive less.le dw add next
    have dx : X = d.L*(U-l) := by linear_combination add - hl
    refine ⟨⟨U-l,dx⟩,d.B-t,pos_of_mul_pos_right (by rw [prod]; positivity) pt.le,?_,U-l-z,?_⟩
    · rw [sub_sub_cancel,mul_comm,prod]
    · have defU : U = d.R*X+d.B-V := rfl
      linear_combination -hz + defU + d.R*dx
termination_by X.toNat
decreasing_by omega

end Params
end ErdosStraus.Coordinate.Vieta
