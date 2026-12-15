module

public import ErdosStraus.PointwiseBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Recovery within a fixed gcd pattern. The two indices determine the
denominators once a is known. We also record the other factorizations used
to recover solutions in the five small-index cases.
-/
public section
namespace ErdosStraus.Pointwise
variable {m n : ℕ} {r s : Row m n}

/-- Two rows have the same three complements in the reduced denominator. -/
structure Pattern (r s : Row m n) : Prop where
  p : r.P₁ = s.P₁
  t : r.P₂ = s.P₂
  w : r.P₃ = s.P₃

namespace Pattern
variable (h : Pattern r s)
include h

theorem u : r.u = s.u := by rw [Row.u,Row.u,h.t,h.w]
theorem q : r.q = s.q := by rw [Row.q,Row.q,h.p,h.t]

theorem denoms (a : r.a = s.a) (b : r.b = s.b) (c : r.c = s.c) (d : r.d = s.d) :
    r.denoms = s.denoms := by
  have x : r.n₁ = s.n₁ :=
    Nat.eq_of_mul_eq_mul_right s.pos₁ (by rw [← h.p,r.part₁,h.p,s.part₁])
  have y : r.n₂ = s.n₂ :=
    Nat.eq_of_mul_eq_mul_right s.pos₂ (by rw [← h.t,r.part₂,h.t,s.part₂])
  have z : r.n₃ = s.n₃ :=
    Nat.eq_of_mul_eq_mul_right s.pos₃ (by rw [← h.w,r.part₃,h.w,s.part₃])
  rw [Row.denoms,Row.denoms,a,b,c,d,x,y,z]

theorem recoverABC (a : r.a = s.a) (b : r.b = s.b) (c : r.c = s.c) :
    r.denoms = s.denoms := by
  apply h.denoms a b c
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos r.num r.ha) r.hb) r.hc)
  rw [r.eq,a,b,c,h.p,h.t,h.w,← s.eq]

theorem recoverACD (i : Indices r) (i' : Indices s)
    (a : r.a = s.a) (c : r.c = s.c) (d : r.d = s.d) : r.denoms = s.denoms := by
  have z : i.z = i'.z := by
    apply Nat.eq_of_mul_eq_mul_left r.upos
    apply Nat.add_left_cancel (n := r.P₁)
    rw [← i.ez,a,c,d,h.p,h.u,i'.ez]
  apply h.denoms a _ c d
  apply Nat.eq_of_mul_eq_mul_left r.upos
  apply Nat.eq_of_mul_eq_mul_right i.hz
  rw [i.bz,h.t,h.w,a,c,h.u,z,i'.bz]

theorem recoverABD (i : Indices r) (i' : Indices s)
    (a : r.a = s.a) (b : r.b = s.b) (d : r.d = s.d) : r.denoms = s.denoms := by
  have y : i.y = i'.y := by
    apply Nat.eq_of_mul_eq_mul_left r.qpos
    apply Nat.add_left_cancel (n := r.P₃)
    rw [← i.ey,a,b,d,h.w,h.q,i'.ey]
  apply h.denoms a b _ d
  apply Nat.eq_of_mul_eq_mul_left r.qpos
  apply Nat.eq_of_mul_eq_mul_right i.hy
  rw [i.cy,h.p,h.t,a,b,h.q,y,i'.cy]

theorem recoverAYZ (i : Indices r) (i' : Indices s)
    (a : r.a = s.a) (y : i.y = i'.y) (z : i.z = i'.z) : r.denoms = s.denoms := by
  have bd : r.b*r.d = s.b*s.d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos r.num r.ha)
    rw [← mul_assoc,← mul_assoc,i.ey,h.w,h.q,y,a,i'.ey]
  have cd : r.c*r.d = s.c*s.d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos r.num r.ha)
    rw [← mul_assoc,← mul_assoc,i.ez,h.p,h.u,z,a,i'.ez]
  have aux (v : Row m n) :
      v.P₁*(v.b*v.d)+v.P₃*(v.c*v.d)+v.P₂*v.a*v.d = m*v.a*(v.b*v.d)*(v.c*v.d) := by
    calc
      _ = (v.P₁*v.b+v.P₂*v.a+v.P₃*v.c)*v.d := by ring
      _ = _ := by rw [← v.eq]; ring
  have d : r.d = s.d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos r.pos₂ r.ha)
    apply Nat.add_left_cancel (n := r.P₁*(r.b*r.d)+r.P₃*(r.c*r.d))
    rw [aux r,h.p,h.t,h.w,a,bd,cd,aux s]
  apply h.recoverACD i i' a _ d
  exact Nat.eq_of_mul_eq_mul_right s.hd (by rw [← d,cd,d])

end Pattern

namespace Row
variable (r : Row m n)

theorem b_dvd : r.b ∣ r.P₂*r.a+r.P₃*r.c := by
  apply (Nat.dvd_add_iff_right (dvd_mul_left r.b r.P₁)).mpr
  rw [← add_assoc,← r.eq]
  exact ⟨m*r.a*r.c*r.d,by ring⟩

theorem a_dvd : r.a ∣ r.P₁*r.b+r.P₃*r.c := by
  apply (Nat.dvd_add_iff_right (dvd_mul_left r.a r.P₂)).mpr
  rw [← add_assoc,add_comm (r.P₂*r.a),← r.eq]
  exact ⟨m*r.b*r.c*r.d,by ring⟩

theorem gap_dvd : (m*r.a*r.c*r.d-r.P₁) ∣ r.P₁*r.P₂+m*r.P₃*r.c^2*r.d := by
  have h : r.P₂ < m*r.b*r.c*r.d := by
    apply Nat.lt_of_mul_lt_mul_right (a := r.a)
    rw [show m*r.b*r.c*r.d*r.a = m*r.a*r.b*r.c*r.d by ring,r.eq]
    have l := Nat.mul_pos r.pos₃ r.hc
    omega
  let X := m*r.a*r.c*r.d-r.P₁
  let Y := m*r.b*r.c*r.d-r.P₂
  have hx : X+r.P₁ = m*r.a*r.c*r.d := Nat.sub_add_cancel r.lower.le
  have hy : Y+r.P₂ = m*r.b*r.c*r.d := Nat.sub_add_cancel h.le
  refine ⟨Y,?_⟩
  change _ = X*Y
  apply Nat.add_left_cancel (n := X*r.P₂+Y*r.P₁+r.P₁*r.P₂)
  calc
    _ = (X+r.P₁)*r.P₂+(Y+r.P₂)*r.P₁+m*r.P₃*r.c^2*r.d := by ring
    _ = (r.P₁*r.b+r.P₂*r.a+r.P₃*r.c)*(m*r.c*r.d) := by rw [hx,hy]; ring
    _ = (X+r.P₁)*(Y+r.P₂) := by rw [← r.eq,hx,hy]; ring
    _ = _ := by ring

end Row
end ErdosStraus.Pointwise
