module

public import ErdosStraus.FlipNormal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Auxiliary bounds for a change of coefficient at any positive numerator.
Here m=1 covers simultaneous integrality, even when neither quotient
is required to be a multiple of four.
-/
public section
namespace ErdosStraus.Flip
variable {m p a b s c d u v j : ℕ}

theorem add_le_prod {x y : ℕ} (px : 0 < x) (py : 0 < y) : x+y ≤ x*y+1 := by
  obtain ⟨l,el⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x from px)
  obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y from py)
  rw [el,en,add_mul,one_mul,mul_add,mul_one]
  omega

private theorem expand_bound {x y z : ℕ} (hx : 2 ≤ x) (le : x*y ≤ x*z+y+m) :
    y ≤ 2*z+m := by
  obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le hx
  rw [ek,add_mul,add_mul] at le
  by_contra! big
  have := Nat.mul_le_mul_left k (show z ≤ y by omega)
  omega

namespace Normal
variable (r : Normal m p a b s c d u v j)
include r

theorem md : m*(b*u*v) = d+u+j := by rw [r.balance]; ring

theorem tail : a*d+v = u*c := by
  have pos := Nat.mul_pos (Nat.mul_pos r.pm r.pa) r.pb
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [mul_add (m*a*b),← r.sum,← mul_assoc (m*a*b) u,← r.shift,add_mul,one_mul]
  rw [show m*a*b*(a*d)+(c+a+b) = p*a+b+c by rw [r.input]; ring,r.product]

theorem mbv : 2 ≤ m*b*v := by
  have pc := r.pc
  have hi : a < m*b*v*a := by rw [show m*b*v*a = m*a*b*v by ring,← r.sum]; omega
  by_contra! small
  have e := Nat.mul_le_mul_right a (show m*b*v ≤ 1 by omega)
  rw [one_mul] at e
  omega

theorem bound_a : m*a ≤ 2*d+m+2 := by
  have small : 2*u ≤ d+u+j := by
    rw [← r.md,show m*(b*u*v) = m*b*v*u by ring]
    exact Nat.mul_le_mul_right _ r.mbv
  have label : m*a*j ≤ d+u+j+m := by
    rw [mul_assoc,r.label,← r.md]
    simpa only [mul_add,mul_one] using Nat.mul_le_mul_left m (add_le_prod (Nat.mul_pos r.pb r.pu) r.pv)
  by_contra! bad
  have gt := Nat.mul_lt_mul_of_pos_right bad r.pj
  have := Nat.le_mul_of_pos_right (2*d+m) r.pj
  rw [add_mul (2*d+m) 2] at gt
  omega

theorem bound_b : m*b ≤ 2*d+m+2 := by
  have c_le := Nat.le_mul_of_pos_left c r.pu
  rw [← r.tail] at c_le
  have le : m*a*b ≤ a*(d+1)+b+1 := by
    have add := add_le_prod (Nat.mul_pos (Nat.mul_pos r.pm r.pa) r.pb) r.pv
    rw [← r.sum] at add
    rw [mul_add,mul_one]
    omega
  by_cases big : 2 ≤ m*a
  · rw [show 2*d+m+2 = 2*(d+1)+m by omega]
    apply expand_bound big
    have scaled := Nat.mul_le_mul_left m le
    rw [show m*(m*a*b) = m*a*(m*b) by ring,
      show m*(a*(d+1)+b+1) = m*a*(d+1)+m*b+m by ring] at scaled
    exact scaled
  have pm := r.pm
  have pa := r.pa
  have one : m*a = 1 := by have := Nat.mul_pos pm pa; omega
  have m1 : m = 1 := Nat.eq_one_of_mul_eq_one_right one
  have a1 : a = 1 := Nat.eq_one_of_mul_eq_one_left one
  have sum := r.sum
  have pc := r.pc
  rw [m1,a1,one_mul,one_mul] at sum
  rw [a1,one_mul] at c_le
  rw [m1,one_mul]
  have v2 : 2 ≤ v := by
    by_contra! small
    have := Nat.mul_le_mul_left b (show v ≤ 1 by omega)
    rw [mul_one] at this
    omega
  have sum_le : 2*b+v ≤ b*v+2 := by
    obtain ⟨x,ex⟩ := Nat.exists_eq_add_of_le v2
    rw [ex,mul_add,mul_comm b 2]
    have := Nat.le_mul_of_pos_left x r.pb
    omega
  omega

theorem sum_le (ma : 3 ≤ m*a) (mb : 3 ≤ m*b) : u+j ≤ 2*d+m := by
  have hu : 3*u ≤ d+u+j := by
    have := Nat.le_mul_of_pos_right (m*b*u) r.pv
    exact (Nat.mul_le_mul_right u mb).trans (this.trans_eq r.balance.symm)
  have hj : 3*j ≤ d+u+j+m := by
    refine (Nat.mul_le_mul_right _ ma).trans ?_
    rw [mul_assoc,r.label,← r.md]
    simpa only [mul_add,mul_one] using Nat.mul_le_mul_left m
      (add_le_prod (Nat.mul_pos r.pb r.pu) r.pv)
  omega

theorem ratio : u*j*(m^2*a*b) = m*(b*u)*(m*(b*u+v)) := by
  rw [← r.label]; ring

theorem scale : u*j*(m^2*a*b) ≤ (d+(u+j))*(d+(u+j)+m) ∧
    (u*j*(m^2*a*b) = (d+(u+j))*(d+(u+j)+m) → v = 1) := by
  have z := Nat.mul_pos r.pb r.pu
  have l := Nat.mul_le_mul_left m (Nat.le_mul_of_pos_right (b*u) r.pv)
  have h : m*(b*u+v) ≤ m*(b*u*v)+m := by
    simpa only [mul_add,mul_one] using Nat.mul_le_mul_left m (add_le_prod z r.pv)
  rw [r.ratio,← add_assoc,← r.md]
  refine ⟨Nat.mul_le_mul l h,fun eq => ?_⟩
  by_contra bad
  have big : b*u < b*u*v := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < v by have := r.pv; omega) z
  have hi := Nat.mul_lt_mul_of_pos_left big r.pm
  exact (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi
    (Nat.mul_pos r.pm (Nat.add_pos_left z v))) (Nat.mul_le_mul_left _ h)).ne eq

end Normal
end ErdosStraus.Flip
