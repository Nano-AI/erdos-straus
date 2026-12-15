module

public import ErdosStraus.PointwiseNormalize
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Auxiliary indices for the three-term pointwise bound.
The pattern fixes two moduli u, q. The third factor v is defined by
P₂ = u*q*v. The auxiliary indices y, z are not the denominators.
-/
public section
namespace ErdosStraus.Pointwise
variable {m n : ℕ}

namespace Row
variable (r : Row m n)

@[expose] def u := r.P₂.gcd r.P₃
@[expose] def q := r.P₁.gcd r.P₂

theorem upos : 0 < r.u := Nat.gcd_pos_of_pos_left _ r.pos₂
theorem qpos : 0 < r.q := Nat.gcd_pos_of_pos_left _ r.pos₁
theorem u₂ : r.u ∣ r.P₂ := Nat.gcd_dvd_left _ _
theorem u₃ : r.u ∣ r.P₃ := Nat.gcd_dvd_right _ _
theorem q₁ : r.q ∣ r.P₁ := Nat.gcd_dvd_left _ _
theorem q₂ : r.q ∣ r.P₂ := Nat.gcd_dvd_right _ _

theorem div₁ : r.P₁ ∣ n := ⟨r.n₁,r.part₁.symm.trans (mul_comm _ _)⟩
theorem div₂ : r.P₂ ∣ n := ⟨r.n₂,r.part₂.symm.trans (mul_comm _ _)⟩
theorem div₃ : r.P₃ ∣ n := ⟨r.n₃,r.part₃.symm.trans (mul_comm _ _)⟩

theorem um : r.u.Coprime m := r.red.symm.of_dvd_left (dvd_trans r.u₂ r.div₂)
theorem qm : r.q.Coprime m := r.red.symm.of_dvd_left (dvd_trans r.q₂ r.div₂)
theorem qP : r.q.Coprime r.P₃ := r.primitive
theorem uq : r.u.Coprime r.q := r.qP.symm.of_dvd_left r.u₃

theorem ub : r.u.Coprime r.b :=
  (r.unit₂.of_dvd_left r.u₂).of_dvd_right ⟨r.c*r.d,by ring⟩
theorem qc : r.q.Coprime r.c :=
  (r.unit₂.of_dvd_left r.q₂).of_dvd_right ⟨r.b*r.d,by ring⟩
theorem qt : r.q.Coprime (r.a*r.d) :=
  (r.unit₁.of_dvd_left r.q₁).of_dvd_right ⟨r.c,by ring⟩

theorem lower : r.P₁ < m*r.a*r.c*r.d := by
  have h := Nat.mul_pos r.pos₃ r.hc
  apply Nat.lt_of_mul_lt_mul_right (a := r.b)
  rw [show m*r.a*r.c*r.d*r.b = m*r.a*r.b*r.c*r.d by ring,r.eq]
  omega

theorem upper : m*r.a*r.c*r.d ≤ 3*r.P₁ := by
  have l := r.first
  have s := r.second
  apply Nat.le_of_mul_le_mul_right _ r.hb
  rw [show m*r.a*r.c*r.d*r.b = m*r.a*r.b*r.c*r.d by ring,r.eq,mul_assoc 3]
  omega

theorem lower₃ : r.P₃ < m*r.a*r.b*r.d := by
  have h := Nat.mul_pos r.pos₁ r.hb
  apply Nat.lt_of_mul_lt_mul_right (a := r.c)
  rw [show m*r.a*r.b*r.d*r.c = m*r.a*r.b*r.c*r.d by ring,r.eq]
  omega

theorem exists_v : ∃ v : ℕ, 0 < v ∧ r.P₂ = r.u*r.q*v ∧ r.u*v ∣ r.n₁ := by
  obtain ⟨v,hv⟩ := r.uq.mul_dvd_of_dvd_of_dvd r.u₂ r.q₂
  have pe : 0 < r.P₂ := r.pos₂
  rw [hv] at pe
  refine ⟨v,Nat.pos_of_mul_pos_left pe,hv,?_⟩
  have l := Nat.lcm_dvd r.div₁ r.div₂
  have d := Nat.mul_dvd_mul_left r.q l
  rw [show r.q * r.P₁.lcm r.P₂ = r.P₁*r.P₂ from Nat.gcd_mul_lcm _ _, hv] at d
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos r.qpos r.pos₁)
  rwa [show r.q*r.P₁*(r.u*v) = r.P₁*(r.u*r.q*v) by ring,
    show r.q*r.P₁*r.n₁ = r.q*n by rw [mul_assoc,mul_comm r.P₁,r.part₁]]

theorem exists_z : ∃ z : ℕ, 0 < z ∧ m*r.a*r.c*r.d = r.P₁+r.u*z ∧
    r.u*r.b*z = r.P₂*r.a + r.P₃*r.c := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_lt r.lower
  have E : m*r.a*r.c*r.d = r.P₁+(k+1) := by omega
  have F : r.b*(k+1) = r.P₂*r.a + r.P₃*r.c := by
    apply Nat.add_left_cancel (n := r.P₁*r.b)
    calc
      _ = (r.P₁+(k+1))*r.b := by ring
      _ = m*r.a*r.b*r.c*r.d := by rw [← E]; ring
      _ = _ := by rw [r.eq,add_assoc]
  have dv : r.u ∣ r.b*(k+1) := F.symm ▸
    dvd_add (dvd_mul_of_dvd_left r.u₂ _) (dvd_mul_of_dvd_left r.u₃ _)
  obtain ⟨z,ez⟩ := r.ub.dvd_of_dvd_mul_left dv
  exact ⟨z,Nat.pos_of_mul_pos_left (show 0 < r.u*z by rw [← ez]; omega),
    by rw [E,ez],by rw [← F,ez]; ring⟩

theorem exists_y : ∃ y : ℕ, 0 < y ∧ m*r.a*r.b*r.d = r.P₃+r.q*y ∧
    r.q*r.c*y = r.P₁*r.b + r.P₂*r.a := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_lt r.lower₃
  have E : m*r.a*r.b*r.d = r.P₃+(k+1) := by omega
  have F : r.c*(k+1) = r.P₁*r.b + r.P₂*r.a := by
    apply Nat.add_right_cancel (m := r.P₃*r.c)
    calc
      _ = (r.P₃+(k+1))*r.c := by ring
      _ = m*r.a*r.b*r.c*r.d := by rw [← E]; ring
      _ = _ := r.eq
  have dv : r.q ∣ r.c*(k+1) := F.symm ▸
    dvd_add (dvd_mul_of_dvd_left r.q₁ _) (dvd_mul_of_dvd_left r.q₂ _)
  obtain ⟨y,ey⟩ := r.qc.dvd_of_dvd_mul_left dv
  exact ⟨y,Nat.pos_of_mul_pos_left (show 0 < r.q*y by rw [← ey]; omega),
    by rw [E,ey],by rw [← F,ey]; ring⟩

end Row

/-- The data used for the five divisor estimates and the modular inverse step. -/
structure Indices (r : Row m n) where
  v : ℕ
  y : ℕ
  z : ℕ
  hv : 0 < v
  hy : 0 < y
  hz : 0 < z
  factor : r.P₂ = r.u*r.q*v
  divides : r.u*v ∣ r.n₁
  ey : m*r.a*r.b*r.d = r.P₃+r.q*y
  ez : m*r.a*r.c*r.d = r.P₁+r.u*z
  cy : r.q*r.c*y = r.P₁*r.b + r.P₂*r.a
  bz : r.u*r.b*z = r.P₂*r.a + r.P₃*r.c

theorem Row.has_indices (r : Row m n) : Nonempty (Indices r) := by
  obtain ⟨v,hv,f,dv⟩ := r.exists_v
  obtain ⟨y,hy,ey,cy⟩ := r.exists_y
  obtain ⟨z,hz,ez,bz⟩ := r.exists_z
  exact ⟨⟨v,y,z,hv,hy,hz,f,dv,ey,ez,cy,bz⟩⟩

end ErdosStraus.Pointwise
