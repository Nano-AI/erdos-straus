module

public import ErdosStraus.PointwiseDifference
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two solutions in the same dyadic y interval have normalized differences
inside a hyperbolic region. Only y needs subdivision, regardless of the
relative sizes of the other variables.
-/
public section
namespace ErdosStraus.Pointwise
variable {m n R : ℕ} {r s : Row m n}

private theorem abs_step {M a b U : ℕ} {j : ℤ} (hM : 0 < M)
    (e : (a : ℤ)-b = M*j) (ha : a ≤ U) (hb : b ≤ U) :
    j.natAbs ≤ U := by
  refine (Nat.le_mul_of_pos_left _ hM).trans ?_
  change (M : ℤ).natAbs*j.natAbs ≤ U
  rw [← Int.natAbs_mul,← e]
  omega

private theorem same_dyadic {a b : ℕ} (hb : 0 < b) (e : Nat.log 2 a = Nat.log 2 b) :
    a ≤ 2*b := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  rw [e,pow_succ,mul_comm] at h
  exact h.le.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hb.ne'))

namespace Steps
variable {i : Indices r} {i' : Indices s} {j l : ℤ} (t : Steps i i' j l)
include t

theorem symm : Steps i' i (-j) (-l) := by
  refine ⟨⟨t.pattern.p.symm,t.pattern.t.symm,t.pattern.w.symm⟩,t.a.symm,?_,?_⟩
  · rw [← t.a,mul_neg,← t.z,neg_sub]
  · rw [← t.a,mul_neg,← t.y,neg_sub]

theorem determinant_le : (determinant r j l).natAbs ≤ height n := by
  have uj := abs_step (Nat.mul_pos r.num r.ha) t.z i.z_le i'.z_le
  have vl := abs_step (Nat.mul_pos r.num r.ha) t.y i.y_le i'.y_le
  have u := Nat.le_of_dvd r.den (dvd_trans r.u₂ r.div₂)
  have q := Nat.le_of_dvd r.den (dvd_trans r.q₂ r.div₂)
  unfold determinant
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  change r.u*r.P₃*j.natAbs + r.q*r.P₁*l.natAbs ≤ _
  calc
    _ ≤ n*n*(18*n^3) + n*n*(18*n^3) := Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul u (Nat.le_of_dvd r.den r.div₃)) uj)
      (Nat.mul_le_mul (Nat.mul_le_mul q (Nat.le_of_dvd r.den r.div₁)) vl)
    _ = _ := by unfold height; ring

private theorem volume_ordered (h : Large R i)
    (e : Nat.log 2 i.y = Nat.log 2 i'.y) (z : i'.z ≤ i.z) :
    (j.natAbs+1)*(l.natAbs+1) ≤ R := by
  have y := same_dyadic i.hy e.symm
  have u := Nat.mul_le_mul_left m h.a_le
  have p := h.y
  have q := h.z
  have jle : m*r.a*(j.natAbs+1) ≤ 2*i.z := by
    rw [mul_add,mul_one]
    change (↑(m*r.a) : ℤ).natAbs*j.natAbs + m*r.a ≤ _
    rw [← Int.natAbs_mul,← t.z]
    omega
  have lle : m*r.a*(l.natAbs+1) ≤ 4*i.y := by
    rw [mul_add,mul_one]
    change (↑(m*r.a) : ℤ).natAbs*l.natAbs + m*r.a ≤ _
    rw [← Int.natAbs_mul,← t.y]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.mul_pos r.num r.ha) (n := 2))
  calc
    _ = m*r.a*(j.natAbs+1)*(m*r.a*(l.natAbs+1)) := by ring
    _ ≤ 2*i.z*(4*i.y) := Nat.mul_le_mul jle lle
    _ = 8*(i.y*i.z) := by ring
    _ ≤ _ := h.area

theorem volume (h : Large R i) (h' : Large R i')
    (e : Nat.log 2 i.y = Nat.log 2 i'.y) :
    (j.natAbs+1)*(l.natAbs+1) ≤ R := by
  rcases le_total i'.z i.z with z|z
  · exact t.volume_ordered h e z
  · simpa only [Int.natAbs_neg] using t.symm.volume_ordered h' e.symm z

end Steps
end ErdosStraus.Pointwise
