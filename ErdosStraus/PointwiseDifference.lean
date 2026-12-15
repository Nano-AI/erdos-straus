module

public import ErdosStraus.PointwiseLarge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Differences of solutions with the same pattern and the same a.
The signed steps j, l are the differences of the auxiliary indices z, y
divided by m*a. The determinant below is divisible by a. If it vanishes,
the two solutions coincide in the large-index region.
-/
public section
namespace ErdosStraus.Pointwise
variable {m n R : ℕ} {r s : Row m n}

structure Steps {r s : Row m n} (i : Indices r) (i' : Indices s) (j l : ℤ) : Prop where
  pattern : Pattern r s
  a : r.a = s.a
  z : (i.z : ℤ) - i'.z = (↑(m*r.a) : ℤ)*j
  y : (i.y : ℤ) - i'.y = (↑(m*r.a) : ℤ)*l

@[expose] def determinant (r : Row m n) (j l : ℤ) : ℤ :=
  (↑(r.u*r.P₃) : ℤ)*j + (↑(r.q*r.P₁) : ℤ)*l

theorem Pattern.steps (h : Pattern r s) (a : r.a = s.a) (i : Indices r) (i' : Indices s) :
    ∃ j l : ℤ, Steps i i' j l := by
  have ua : r.u.Coprime r.a :=
    (r.unit₃.of_dvd_left r.u₃).of_dvd_right ⟨r.b*r.d,by ring⟩
  have qa : r.q.Coprime r.a :=
    (r.unit₁.of_dvd_left r.q₁).of_dvd_right ⟨r.c*r.d,by ring⟩
  have zm : i'.z ≡ i.z [MOD m*r.a] :=
    index_modEq (x := s.c*s.d) (x' := r.c*r.d) (P := r.P₁) (r.um.mul_right ua)
      (by rw [a,h.p,h.u,← mul_assoc,i'.ez]) (by rw [← mul_assoc,i.ez])
  have ym : i'.y ≡ i.y [MOD m*r.a] :=
    index_modEq (x := s.b*s.d) (x' := r.b*r.d) (P := r.P₃) (r.qm.mul_right qa)
      (by rw [a,h.w,h.q,← mul_assoc,i'.ey]) (by rw [← mul_assoc,i.ey])
  obtain ⟨j,hj⟩ := zm.dvd
  obtain ⟨l,hl⟩ := ym.dvd
  exact ⟨j,l,h,a,hj,hl⟩

private theorem step_divide {M u x x' P z z' : ℕ} {j : ℤ} (hm : 0 < M)
    (e : M*x = P+u*z) (e' : M*x' = P+u*z') (hz : (z : ℤ)-z' = M*j) :
    (u : ℤ)*j = (x : ℤ)-x' := by
  have f : (M : ℤ)*x = P+u*(z : ℤ) := by exact_mod_cast e
  have f' : (M : ℤ)*x' = P+u*(z' : ℤ) := by exact_mod_cast e'
  apply Int.eq_of_mul_eq_mul_left (show (M : ℤ) ≠ 0 by positivity)
  linear_combination -f + f' - (u : ℤ)*hz

private theorem master (r : Row m n) :
    (r.P₁ : ℤ)*(r.b*r.d : ℕ)+ (r.P₃ : ℤ)*(r.c*r.d : ℕ) =
      (r.a : ℤ) * ((m : ℤ)*r.b*r.c*r.d - r.P₂)*r.d := by
  have e : (m : ℤ)*r.a*r.b*r.c*r.d = (r.P₁ : ℤ)*r.b+(r.P₂ : ℤ)*r.a+(r.P₃ : ℤ)*r.c :=
    by exact_mod_cast r.eq
  simp only [Int.natCast_mul]
  linear_combination -(r.d : ℤ)*e

namespace Steps
variable {i : Indices r} {i' : Indices s} {j l : ℤ} (t : Steps i i' j l)
include t

theorem determinant_dvd : r.a ∣ (determinant r j l).natAbs := by
  have Z : (r.u : ℤ)*j = (↑(r.c*r.d) : ℤ) - ↑(s.c*s.d) :=
    step_divide (P := r.P₁) (Nat.mul_pos r.num r.ha)
      (by rw [← mul_assoc,i.ez]) (by rw [t.a,t.pattern.p,t.pattern.u,← mul_assoc,i'.ez]) t.z
  have Y : (r.q : ℤ)*l = (↑(r.b*r.d) : ℤ) - ↑(s.b*s.d) :=
    step_divide (P := r.P₃) (Nat.mul_pos r.num r.ha)
      (by rw [← mul_assoc,i.ey]) (by rw [t.a,t.pattern.w,t.pattern.q,← mul_assoc,i'.ey]) t.y
  have E := master s
  rw [← t.pattern.p,← t.pattern.w,← t.a] at E
  change (↑r.a : ℤ).natAbs ∣ (determinant r j l).natAbs
  rw [Int.natAbs_dvd_natAbs]
  refine ⟨((m : ℤ)*r.b*r.c*r.d - r.P₂)*r.d - ((m : ℤ)*s.b*s.c*s.d - s.P₂)*s.d,?_⟩
  rw [determinant,Int.natCast_mul r.u,Int.natCast_mul r.q]
  linear_combination (r.P₃ : ℤ)*Z + (r.P₁ : ℤ)*Y + master r - E

theorem j_lt (h : Large R i) (h' : Large R i') : j.natAbs < r.q := by
  have z := h.z_lt
  have z' := h'.z_lt
  rw [← t.a,← t.pattern.q] at z'
  apply Nat.lt_of_mul_lt_mul_left (a := m*r.a)
  change ((↑(m*r.a) : ℤ).natAbs)*j.natAbs < _
  rw [← Int.natAbs_mul,← t.z]
  omega

theorem zero (h : Large R i) (h' : Large R i') (e : determinant r j l = 0) :
    j = 0 ∧ l = 0 := by
  have dv : r.q ∣ r.u*r.P₃*j.natAbs := by
    change (↑r.q : ℤ).natAbs ∣ (↑(r.u*r.P₃) : ℤ).natAbs*j.natAbs
    rw [← Int.natAbs_mul,Int.natAbs_dvd_natAbs]
    refine ⟨-(r.P₁ : ℤ)*l,?_⟩
    rw [determinant,Int.natCast_mul r.q] at e
    linear_combination e
  have dj := (r.uq.symm.mul_right r.qP).dvd_of_dvd_mul_left dv
  have j0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt dj (t.j_lt h h'))
  rw [determinant,j0,mul_zero,zero_add] at e
  have p := Nat.mul_pos r.qpos r.pos₁
  exact ⟨j0,(mul_eq_zero.mp e).resolve_left (by positivity)⟩

theorem same (h : Large R i) (h' : Large R i') (e : determinant r j l = 0) :
    r.denoms = s.denoms := by
  obtain ⟨hj,hl⟩ := t.zero h h' e
  have z := t.z
  have y := t.y
  rw [hj,mul_zero] at z
  rw [hl,mul_zero] at y
  exact t.pattern.recoverAYZ i i' t.a (by omega) (by omega)

end Steps
end ErdosStraus.Pointwise
