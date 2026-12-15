module

public import ErdosStraus.PointwiseIndices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities for the pointwise bound. In the first two coordinates
only a single residue class modulo m occurs for each fixed gcd pattern.
-/
public section
namespace ErdosStraus.Pointwise
variable {m n : ℕ}

theorem index_modEq {q P x x' y y' : ℕ} (co : q.Coprime m)
    (e : m*x = P+q*y) (e' : m*x' = P+q*y') : y ≡ y' [MOD m] := by
  apply Nat.ModEq.cancel_left_of_coprime co.symm
  apply Nat.ModEq.add_left_cancel' P
  rw [← e,← e']
  exact (dvd_mul_right m x).modEq_zero_nat.trans (dvd_mul_right m x').modEq_zero_nat.symm

namespace Indices
variable {r : Row m n} (i : Indices r)
include i

theorem inverse : m*r.b*(r.a*r.d) ≡ r.P₃ [MOD r.q] := by
  rw [show m*r.b*(r.a*r.d) = m*r.a*r.b*r.d by ring,i.ey]
  simpa only [add_zero] using (dvd_mul_right r.q i.y).modEq_zero_nat.add_left r.P₃

theorem bz_le : r.b*i.z ≤ 2*r.q*i.v*r.a := by
  apply Nat.le_of_mul_le_mul_left _ r.upos
  rw [← mul_assoc,i.bz,show r.u*(2*r.q*i.v*r.a) = 2*(r.P₂*r.a) by rw [i.factor]; ring]
  have h := r.second
  omega

theorem cy_le : r.q*r.c*i.y ≤ 2*(r.P₁*r.b) := by
  rw [i.cy]
  have h := r.first
  omega

theorem cyz_le : r.c*i.y*i.z ≤ 4*r.P₁*i.v*r.a := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos r.qpos r.hb)
  calc
    _ = r.q*r.c*i.y * (r.b*i.z) := by ring
    _ ≤ 2*(r.P₁*r.b) * (2*r.q*i.v*r.a) := Nat.mul_le_mul i.cy_le i.bz_le
    _ = _ := by ring

theorem ucyz_le : r.u*r.c*i.y*i.z ≤ 4*n*r.a := by
  have d : r.u*i.v ≤ r.n₁ := Nat.le_of_dvd
    (Nat.pos_of_mul_pos_right (show 0 < r.n₁*r.P₁ from r.part₁.symm ▸ r.den)) i.divides
  calc
    _ = r.u*(r.c*i.y*i.z) := by ring
    _ ≤ r.u*(4*r.P₁*i.v*r.a) := Nat.mul_le_mul_left _ i.cyz_le
    _ = (r.u*i.v)*(4*r.P₁*r.a) := by ring
    _ ≤ r.n₁*(4*r.P₁*r.a) := Nat.mul_le_mul_right _ d
    _ = 4*(r.n₁*r.P₁)*r.a := by ring
    _ = _ := by rw [r.part₁]

theorem cyz_le_global : r.c*i.y*i.z ≤ 4*n*r.a := by
  calc
    _ ≤ r.u*(r.c*i.y*i.z) := Nat.le_mul_of_pos_left _ r.upos
    _ = r.u*r.c*i.y*i.z := by ring
    _ ≤ _ := i.ucyz_le

theorem cubic : m*i.y*i.z*(r.c*r.d) ≤ 12*n^2 := by
  have h := r.hc
  have mx := r.upper.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd r.den r.div₁))
  calc
    _ = (r.c*i.y*i.z)*(m*r.d) := by ring
    _ ≤ 4*n*r.a*(m*r.d) := Nat.mul_le_mul_right _ i.cyz_le_global
    _ ≤ 4*n*r.a*(m*r.d)*r.c := Nat.le_mul_of_pos_right _ h
    _ = 4*n*(m*r.a*r.c*r.d) := by ring
    _ ≤ 4*n*(3*n) := Nat.mul_le_mul_left _ mx
    _ = _ := by ring

theorem quintic : m^2*i.y*i.z*(r.a*r.c)*(r.c*r.d)^2 ≤ 36*n^3 := by
  have mx := r.upper.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd r.den r.div₁))
  calc
    _ = (r.c*i.y*i.z)*(m^2*r.a*r.c^2*r.d^2) := by ring
    _ ≤ 4*n*r.a*(m^2*r.a*r.c^2*r.d^2) := Nat.mul_le_mul_right _ i.cyz_le_global
    _ = 4*n*(m*r.a*r.c*r.d)^2 := by ring
    _ ≤ 4*n*(3*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mx 2)
    _ = _ := by ring

/-- One of four short indices captures every solution as soon as either
of the two elementary cutoff inequalities holds. -/
theorem cutoff (R : ℕ) (bound : 12*n^2 ≤ m^3*R^3 ∨ 36*n^3 ≤ m^4*R^5) :
    i.y ≤ m*R ∨ i.z ≤ m*R ∨ r.a*r.c ≤ R ∨ r.c*r.d ≤ R := by
  by_contra! h
  have h0 := r.num
  have hyz := Nat.mul_lt_mul_of_lt_of_lt h.1 h.2.1
  rcases bound with h₁|h₂
  · apply (not_lt_of_ge (i.cubic.trans h₁))
    calc
      _ = m*((m*R)*(m*R))*R := by ring
      _ < m*(i.y*i.z)*(r.c*r.d) := Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_pos_left hyz h0) h.2.2.2
      _ = _ := by ring
  · apply (not_lt_of_ge (i.quintic.trans h₂))
    calc
      _ = m^2*((m*R)*(m*R)) * R * (R*R) := by ring
      _ < m^2*(i.y*i.z)*(r.a*r.c)*(r.c*r.d*(r.c*r.d)) :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_left hyz (by positivity)) h.2.2.1)
            (Nat.mul_lt_mul_of_lt_of_lt h.2.2.2 h.2.2.2)
      _ = _ := by ring

end Indices
end ErdosStraus.Pointwise
