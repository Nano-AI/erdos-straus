module

public import ErdosStraus.FlipWeak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A congruence specific to having a target. For simultaneous integral
quotients u and u+d, a multiple of n in the second position and
p ≡ 1 mod n force −j to be a square modulo n. At n=4 this gives
u+j ≥ 4, and singles out the possible equality case.
-/
public section
namespace ErdosStraus.Flip
variable {n p a b s c d u v j : ℕ}

private theorem neg_square_four {x : ℕ} (h : 4 ∣ x^2+j) (pos : 0 < j) : 3 ≤ j := by
  have sq : x^2%4 = 0 ∨ x^2%4 = 1 := by
    rw [pow_two,Nat.mul_mod]
    have cases : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
    rcases cases with e|e|e|e <;> rw [e] <;> decide
  omega

namespace Normal
variable (r : Normal 1 p a b s c d u v j)
include r

theorem target_iff : (n*a*b ∣ s+1 ∨ n*a*b ∣ s+p) ↔ n ∣ u ∨ n ∣ u+d := by
  have e := r.input
  have f := r.shift
  have pos := Nat.mul_pos r.pa r.pb
  rw [one_mul] at e f
  rw [show s+p = a*b*(u+d) by rw [mul_add]; omega, f,
    show n*a*b = a*b*n by ring, Nat.mul_dvd_mul_iff_left pos, Nat.mul_dvd_mul_iff_left pos]

theorem neg_square (h : n ∣ p-1) (alt : n ∣ u+d) : n ∣ (b*u)^2+j := by
  rw [r.input,one_mul,Nat.add_sub_cancel_left] at h
  have step := dvd_mul_of_dvd_right alt (a*b)
  rw [mul_add] at step
  have ha := (Nat.dvd_add_iff_left h).mpr step
  have prod := dvd_mul_of_dvd_left ha j
  have e : a*b*u*j = ((b*u)^2+j)+(u+d) := by
    rw [show a*b*u*j = b*u*(a*j) by ring,r.label,mul_add,← pow_two]
    have bal := r.balance
    rw [one_mul] at bal
    omega
  rw [e] at prod
  exact (Nat.dvd_add_iff_left alt).mpr prod

theorem four (hm : p%4 = 1) (f : Weak p a b s) :
    4 ≤ u+j ∧ (u+j = 4 → u = 1 ∧ j = 3) := by
  have hu := r.pu
  have hj := r.pj
  rcases r.target_iff.mp f.target with h|h
  · omega
  · have le := neg_square_four (r.neg_square (by omega : 4 ∣ p-1) h) hj
    omega

/-- With d=2 a target has both u,v even. The product 14 that would
give equality in the target bound is then too large. -/
theorem exclude_two (h : d = 2) (f : Weak p a b s) : a*b ≠ 14 := by
  intro e
  have alt := r.target_iff.mp f.target
  have eu : 2 ∣ u := by omega
  have tail := r.tail
  have ce := dvd_mul_of_dvd_left eu c
  have au := r.bound_a
  have bu := r.bound_b
  have sum := r.sum
  rw [one_mul] at au bu
  rw [one_mul,e] at sum
  rw [h] at tail
  have pv := r.pv
  have pu := r.pu
  have low := Nat.mul_le_mul_right c (show 2 ≤ u by omega)
  omega

end Normal
end ErdosStraus.Flip
