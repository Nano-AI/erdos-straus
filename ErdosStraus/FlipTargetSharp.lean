module

public import ErdosStraus.FlipTarget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The sharp bound for one target and one integral quotient. It improves
the simultaneous integrality bound by a factor tending to three.
-/
public section
namespace ErdosStraus.Flip
variable {p a b s c d u v j : ℕ}

private theorem quad : 3*d ≤ d^2+2 ∧ (3*d = d^2+2 → d = 1 ∨ d = 2) := by
  by_cases h : 3 ≤ d
  · have hi := Nat.mul_le_mul_right d h
    rw [← pow_two] at hi
    omega
  have e : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases e with rfl|rfl|rfl <;> decide

private theorem compare_three {U J : ℕ} (low : 4 ≤ U) (hi : U ≤ 2*d+1)
    (le : U ≤ J+1) :
    3*((d+U)*(d+U+1)) ≤ J*((d+4)*(d+5)) ∧
    (3*((d+U)*(d+U+1)) = J*((d+4)*(d+5)) → d = 1 ∨ d = 2 ∨ U = 4) := by
  obtain ⟨x,ex⟩ := Nat.exists_eq_add_of_le low
  have ⟨q,r⟩ := quad (d := d)
  have pos : 3*U ≤ d^2+3*d+5 := by omega
  have fact : 3*((d+U)*(d+U+1))+x*(d^2+3*d+5) =
      (3+x)*((d+4)*(d+5)) + x*(3*U) := by rw [ex]; ring
  have step := Nat.mul_le_mul_right ((d+4)*(d+5)) (show 3+x ≤ J by omega)
  constructor
  · have := Nat.mul_le_mul_left x pos
    omega
  · intro eq
    by_contra! bad
    have := Nat.mul_lt_mul_of_pos_left (show 3*U < d^2+3*d+5 by omega) (by omega : 0 < x)
    omega

namespace Normal
variable (r : Normal 1 p a b s c d u v j)
include r

theorem target_large (hm : p%4 = 1) (f : Weak p a b s)
    (e : 3*(a*b) = (d+4)*(d+5)) : d ≠ 1 ∧ d ≠ 2 := by
  have hi := r.input
  rw [one_mul] at hi
  constructor
  · intro h
    rw [h] at e hi
    rw [mul_one] at hi
    omega
  · intro h
    rw [h] at e
    exact r.exclude_two h f (by omega)

theorem target_small (hm : p%4 = 1) (f : Weak p a b s) (sm : a ≤ 2 ∨ b ≤ 2) :
    3*(a*b) < (d+4)*(d+5) := by
  have hi : a*b ≤ 2*(2*d+3) := by
    have ha := r.bound_a
    have hb := r.bound_b
    rw [one_mul] at ha hb
    rcases sm with x|x
    · exact Nat.mul_le_mul x (by omega)
    · rw [mul_comm]; exact Nat.mul_le_mul x (by omega)
  have ⟨q,qr⟩ := quad (d := d)
  have e : (d+4)*(d+5) = d^2+9*d+20 := by ring
  by_contra! bad
  have := r.target_large hm f (by omega)
  omega

theorem target_bound (hm : p%4 = 1) (f : Weak p a b s) :
    3*(a*b) ≤ (d+4)*(d+5) ∧
    (3*(a*b) = (d+4)*(d+5) → u = 1 ∧ j = 3 ∧ v = 1) := by
  by_cases sm : a ≤ 2 ∨ b ≤ 2
  · have lt := r.target_small hm f sm
    exact ⟨lt.le,fun e => (lt.ne e).elim⟩
  have ⟨l,e⟩ := r.four hm f
  have hi := r.sum_le (by rw [one_mul]; omega) (by rw [one_mul]; omega)
  have ⟨le,eq⟩ := compare_three l hi (add_le_prod r.pu r.pj)
  have ⟨sc,sv⟩ := r.scale
  rw [one_pow,one_mul] at sc sv
  have m := Nat.mul_le_mul_left 3 sc
  rw [mul_left_comm 3] at m
  refine ⟨Nat.le_of_mul_le_mul_left (m.trans le) (Nat.mul_pos r.pu r.pj),?_⟩
  intro h
  have ex := r.target_large hm f h
  rw [h] at m
  have bnd := eq (le_antisymm le m)
  have ⟨u1,j3⟩ := e (by omega)
  refine ⟨u1,j3,sv ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [mul_left_comm 3,h]
  exact le_antisymm m le

theorem target_equality (hm : p%4 = 1) (f : Weak p a b s) :
    3*(a*b) = (d+4)*(d+5) ↔
    3*a = b+1 ∧ s+1 = a*b ∧ d+4 = b ∧ b%12 = 11 := by
  constructor
  · intro h
    obtain ⟨u1,j3,v1⟩ := (r.target_bound hm f).2 h
    have lab := r.label
    have bal := r.balance
    have sh := r.shift
    have alt := r.target_iff.mp f.target
    rw [u1,j3,v1,mul_one] at lab
    rw [u1,j3,v1,one_mul,mul_one,mul_one] at bal
    rw [u1,one_mul,mul_one] at sh
    exact ⟨by omega,sh,by omega,by omega⟩
  · rintro ⟨la,_,db,_⟩
    rw [← mul_assoc,la,db,show d+5 = b+1 by omega,mul_comm]

end Normal

theorem Weak.sharp (f : Weak p a b s) (hp : 1 < p) (hm : p%4 = 1) (hd : p = 1+a*b*d) :
    3*(a*b) ≤ (d+4)*(d+5) ∧
    (3*(a*b) = (d+4)*(d+5) ↔ 3*a = b+1 ∧ s+1 = a*b ∧ d+4 = b ∧ b%12 = 11) := by
  obtain ⟨c,d',u,v,j,r⟩ := f.normal hp
  have e := r.input
  rw [one_mul] at e
  obtain rfl := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos f.pa f.pb)
    (Nat.add_left_cancel (hd.symm.trans e))
  exact ⟨(r.target_bound hm f).1,r.target_equality hm f⟩

end ErdosStraus.Flip
