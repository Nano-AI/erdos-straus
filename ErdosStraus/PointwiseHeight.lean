module

public import ErdosStraus.PointwisePattern
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All integers to be factored in the encoding fit under one polynomial
envelope. Loose constants here keep the divisor bound independent of m. -/
public section
namespace ErdosStraus.Pointwise
variable {m n : ℕ} {r : Row m n}

@[expose] def height (n : ℕ) := 36*n^5

theorem height_mono (n : ℕ) : 18*n^3 ≤ height n := by
  rcases n with _|n
  · decide
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

theorem le_height (n : ℕ) : n ≤ height n := by
  calc
    _ ≤ n^3 := Nat.le_self_pow (by decide) _
    _ ≤ 18*n^3 := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ _ := height_mono _

theorem three_le_eighteen (n : ℕ) : 3*n ≤ 18*n^3 := by
  exact Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _)

namespace Row
variable (r : Row m n)

theorem top : m*r.a*r.c*r.d ≤ 3*n :=
  r.upper.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd r.den r.div₁))

theorem mac_le : m*r.a*r.c ≤ 3*n :=
  (Nat.le_mul_of_pos_right _ r.hd).trans r.top

theorem mad_le : m*r.a*r.d ≤ 3*n := by
  refine (Nat.le_mul_of_pos_right _ r.hc).trans ?_
  rw [mul_right_comm]
  exact r.top

theorem mcd_le : m*r.c*r.d ≤ 3*n := by
  refine (Nat.le_mul_of_pos_right _ r.ha).trans ?_
  rw [show m*r.c*r.d*r.a = m*r.a*r.c*r.d by ring]
  exact r.top

theorem ac_le : r.a*r.c ≤ 3*n := by
  refine (Nat.le_mul_of_pos_left _ r.num).trans ?_
  rw [← mul_assoc]
  exact r.mac_le

theorem cd_le : r.c*r.d ≤ 3*n := by
  refine (Nat.le_mul_of_pos_left _ r.num).trans ?_
  rw [← mul_assoc]
  exact r.mcd_le

theorem a_le : r.a ≤ 3*n := (Nat.le_mul_of_pos_right _ r.hc).trans r.ac_le
theorem c_le : r.c ≤ 3*n := (Nat.le_mul_of_pos_left _ r.ha).trans r.ac_le

theorem b_base_le : r.P₂*r.a+r.P₃*r.c ≤ 6*n^2 := by
  have l := Nat.mul_le_mul (Nat.le_of_dvd r.den r.div₂) r.a_le
  calc
    _ ≤ n*(3*n)+n*(3*n) := Nat.add_le_add l (r.second.trans l)
    _ = _ := by ring

theorem b_le : r.b ≤ 6*n^2 :=
  (Nat.le_of_dvd (Nat.add_pos_left (Nat.mul_pos r.pos₂ r.ha) _) r.b_dvd).trans r.b_base_le

theorem abd_le : m*r.a*r.b*r.d ≤ 18*n^3 := by
  calc
    _ = m*r.a*r.d*r.b := by ring
    _ ≤ 3*n*(6*n^2) := Nat.mul_le_mul r.mad_le r.b_le
    _ = _ := by ring

theorem bc_le : r.b*r.c ≤ 18*n^3 := by
  calc
    _ ≤ 6*n^2*(3*n) := Nat.mul_le_mul r.b_le r.c_le
    _ = _ := by ring

theorem a_base_le : r.P₁*r.b+r.P₃*r.c ≤ 18*n^3 := by
  have h : r.c ≤ 6*n^2 := r.c_le.trans
    (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))
  calc
    _ ≤ n*(6*n^2)+n*(6*n^2) := Nat.add_le_add
      (Nat.mul_le_mul (Nat.le_of_dvd r.den r.div₁) r.b_le)
      (Nat.mul_le_mul (Nat.le_of_dvd r.den r.div₃) h)
    _ = 12*n^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem gap_base_le : r.P₁*r.P₂+m*r.P₃*r.c^2*r.d ≤ 18*n^3 := by
  calc
    _ = r.P₁*r.P₂+(m*r.c*r.d)*r.P₃*r.c := by ring
    _ ≤ n*n+3*n*n*(3*n) := Nat.add_le_add
      (Nat.mul_le_mul (Nat.le_of_dvd r.den r.div₁) (Nat.le_of_dvd r.den r.div₂))
      (Nat.mul_le_mul (Nat.mul_le_mul r.mcd_le (Nat.le_of_dvd r.den r.div₃)) r.c_le)
    _ = n^2+9*n^3 := by ring
    _ ≤ n^3+9*n^3 := Nat.add_le_add_right (Nat.pow_le_pow_right r.den (by decide)) _
    _ = 10*n^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end Row

namespace Indices
variable (i : Indices r)
include i

theorem y_le : i.y ≤ 18*n^3 := by
  refine (Nat.le_mul_of_pos_left _ r.qpos).trans ((Nat.le_add_left _ r.P₃).trans ?_)
  rw [← i.ey]
  exact r.abd_le

theorem z_le : i.z ≤ 18*n^3 := by
  refine (Nat.le_mul_of_pos_left _ r.upos).trans ((Nat.le_add_left _ r.P₁).trans ?_)
  rw [← i.ez]
  exact r.top.trans (three_le_eighteen n)

end Indices
end ErdosStraus.Pointwise
