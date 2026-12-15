module

public import ErdosStraus.Allocation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A general composite solution with specified common factors. The tag of
each denominator is given by its gcd with n. Normalizing by those gcds
leaves X, K and Z in this order, whether or not Z lies between X and K.
-/
public section
namespace ErdosStraus.Allocation

structure Point where
  u : Factors
  X : ℕ
  K : ℕ
  Z : ℕ
  w : ℕ
  d : ℕ
  xp : 0 < X
  kp : 0 < K
  zp : 0 < Z
  first : 4*X = u.B*u.C*u.G+u.S*w
  second : w*K = u.A*u.C*X+u.B*u.L*d
  third : d*Z = X*K
  copX : (u.B*u.C*u.G).Coprime X
  copK : (u.A*u.S*u.C).Coprime K
  copZ : (u.L*u.S*u.B).Coprime Z

namespace Point
variable (r : Point)

@[expose] def x := r.u.left*r.X
@[expose] def y := r.u.right*r.K
@[expose] def z := r.u.middle*r.Z

theorem x_pos : 0 < r.x := Nat.mul_pos r.u.lpos r.xp
theorem y_pos : 0 < r.y := Nat.mul_pos r.u.rpos r.kp
theorem z_pos : 0 < r.z := Nat.mul_pos r.u.mpos r.zp

theorem core : 4*r.X*r.K*r.Z = r.u.B*r.u.C*r.u.G*r.K*r.Z +
    r.u.A*r.u.S*r.u.C*r.X*r.Z + r.u.L*r.u.S*r.u.B*r.X*r.K := by
  rw [r.first,add_mul,add_mul,mul_assoc r.u.S r.w,r.second]
  rw [show r.u.L*r.u.S*r.u.B*r.X*r.K = r.u.L*r.u.S*r.u.B*(r.d*r.Z)
    by rw [r.third]; ring]
  ring

theorem equation : 4*r.x*r.y*r.z = r.u.n*(r.x*r.y+r.x*r.z+r.y*r.z) := by
  calc
    _ = r.u.left*r.u.right*r.u.middle*(4*r.X*r.K*r.Z) := by unfold x y z; ring
    _ = _ := by
      rw [r.core]
      unfold x y z Factors.n Factors.left Factors.right Factors.middle
      ring

/-- Two simple inequalities suffice for the strict order used in the
counting argument. No asymptotic assumptions are needed here. -/
theorem ordered (low : r.u.S*r.w < r.u.B*r.u.C*r.u.G)
    (high : r.u.A*r.u.C^2*r.u.G < r.u.L*r.d) : r.x < r.z ∧ r.z < r.y := by
  have hd : 0 < r.d := Nat.pos_of_mul_pos_right
    (show 0 < r.d*r.Z by rw [r.third]; exact Nat.mul_pos r.xp r.kp)
  have lw : r.u.S*r.u.L*r.d < r.u.C*r.u.G*r.K := by
    apply Nat.lt_of_mul_lt_mul_left (a := r.w)
    calc
      _ = r.u.S*r.w*(r.u.L*r.d) := by ring
      _ < r.u.B*r.u.C*r.u.G*(r.u.L*r.d) :=
        Nat.mul_lt_mul_of_pos_right low (Nat.mul_pos r.u.lp hd)
      _ = r.u.C*r.u.G*(r.u.B*r.u.L*r.d) := by ring
      _ ≤ r.u.C*r.u.G*(r.w*r.K) := Nat.mul_le_mul_left _
        (by rw [r.second]; exact Nat.le_add_left _ _)
      _ = _ := by ring
  have hi : r.u.A*r.u.C*r.X < r.u.B*r.u.L*r.d := by
    have sm : r.X ≤ r.u.B*r.u.C*r.u.G := by have := r.first; omega
    calc
      _ ≤ r.u.A*r.u.C*(r.u.B*r.u.C*r.u.G) := Nat.mul_le_mul_left _ sm
      _ = r.u.B*(r.u.A*r.u.C^2*r.u.G) := by ring
      _ < r.u.B*(r.u.L*r.d) := Nat.mul_lt_mul_of_pos_left high r.u.bp
      _ = _ := by ring
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := r.d)
    calc
      _ = (r.u.D*r.u.A*r.X)*(r.u.S*r.u.L*r.d) := by unfold x Factors.left; ring
      _ < (r.u.D*r.u.A*r.X)*(r.u.C*r.u.G*r.K) :=
        Nat.mul_lt_mul_of_pos_left lw (Nat.mul_pos (Nat.mul_pos r.u.dp r.u.ap) r.xp)
      _ = _ := by unfold z Factors.middle; rw [← mul_assoc r.d, mul_right_comm r.d _ r.Z,r.third]; ring
  · apply Nat.lt_of_mul_lt_mul_left (a := r.d)
    calc
      _ = (r.u.D*r.u.G*r.K)*(r.u.A*r.u.C*r.X) := by
        unfold z Factors.middle
        rw [← mul_assoc r.d, mul_right_comm r.d _ r.Z,r.third]; ring
      _ < (r.u.D*r.u.G*r.K)*(r.u.B*r.u.L*r.d) :=
        Nat.mul_lt_mul_of_pos_left hi (Nat.mul_pos (Nat.mul_pos r.u.dp r.u.gp) r.kp)
      _ = _ := by unfold y Factors.right; ring

theorem unique {q : Point} (en : r.u.n = q.u.n) (ex : r.x = q.x)
    (ey : r.y = q.y) (ez : r.z = q.z) : r = q := by
  have l : r.u.left = q.u.left := by
    rw [←r.u.gcd_left r.copX,←q.u.gcd_left q.copX,en,show r.u.left*r.X = q.u.left*q.X from ex]
  have y' : r.u.right = q.u.right := by
    rw [←r.u.gcd_right r.copK,←q.u.gcd_right q.copK,en,show r.u.right*r.K = q.u.right*q.K from ey]
  have z' : r.u.middle = q.u.middle := by
    rw [←r.u.gcd_middle r.copZ,←q.u.gcd_middle q.copZ,en,show r.u.middle*r.Z = q.u.middle*q.Z from ez]
  have hu := r.u.recover l y' z'
  have hx : r.X = q.X := by
    apply Nat.eq_of_mul_eq_mul_left q.u.lpos
    unfold x at ex
    rwa [l] at ex
  have hk : r.K = q.K := by
    apply Nat.eq_of_mul_eq_mul_left q.u.rpos
    unfold y at ey
    rwa [y'] at ey
  have hz : r.Z = q.Z := by
    apply Nat.eq_of_mul_eq_mul_left q.u.mpos
    unfold z at ez
    rwa [z'] at ez
  have hw : r.w = q.w := by
    apply Nat.eq_of_mul_eq_mul_left q.u.sp
    apply Nat.add_left_cancel (n := q.u.B*q.u.C*q.u.G)
    rw [←q.first,←hx,r.first,hu]
  have hd : r.d = q.d := by
    apply Nat.eq_of_mul_eq_mul_right q.zp
    rw [q.third,←hz,r.third,hx,hk]
  cases r
  cases q
  simp_all only

end Point
end ErdosStraus.Allocation
