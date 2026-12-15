module

public import ErdosStraus.FlipBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A sharp bound for the simultaneous divisor tests with *any* positive
numerator. At m=1 it bounds even two integral quotients. At m=4 it
gives 16ab ≤ (d+2)(d+6) with d = (p−1)/(4ab).
-/
public section
namespace ErdosStraus.Flip
variable {m p a b s c d u v j : ℕ}

private theorem compare_prod {U J : ℕ} (low : 2 ≤ U) (hi : U ≤ 2*d+m)
    (le : U ≤ J+1) :
    (d+U)*(d+U+m) ≤ J*((d+2)*(d+2+m)) ∧
    ((d+U)*(d+U+m) = J*((d+2)*(d+2+m)) → U = 2) := by
  obtain ⟨x,ex⟩ := Nat.exists_eq_add_of_le low
  have pos : U < d^2+(m+2)*d+m+2 := by rw [add_mul]; omega
  have fact : (d+U)*(d+U+m)+x*(d^2+(m+2)*d+m+2) =
      (1+x)*((d+2)*(d+2+m)) + x*U := by rw [ex]; ring
  have step := Nat.mul_le_mul_right ((d+2)*(d+2+m)) (show 1+x ≤ J by omega)
  constructor
  · have h := Nat.mul_le_mul_left x pos.le
    omega
  · intro eq
    by_contra ne
    have h := Nat.mul_lt_mul_of_pos_left pos (by omega : 0 < x)
    omega

namespace Normal
variable (r : Normal m p a b s c d u v j)
include r

theorem small_min (small : m*a ≤ 2 ∨ m*b ≤ 2) : m^2*a*b < (d+2)*(d+2+m) := by
  have pd := r.pd
  have pm := r.pm
  calc
    _ = m*a*(m*b) := by ring
    _ ≤ 2*(2*d+m+2) := by
      rcases small with x | x
      · exact Nat.mul_le_mul x r.bound_b
      · rw [mul_comm]; exact Nat.mul_le_mul x r.bound_a
    _ < 2*(2*d+m+2)+d*(d+m) := Nat.lt_add_of_pos_right (by positivity)
    _ = _ := by ring

theorem comparison (ma : 3 ≤ m*a) (mb : 3 ≤ m*b) :
    (d+(u+j))*(d+(u+j)+m) ≤ u*j*((d+2)*(d+2+m)) ∧
    ((d+(u+j))*(d+(u+j)+m) = u*j*((d+2)*(d+2+m)) → u+j = 2) :=
  compare_prod (by have := r.pu; have := r.pj; omega) (r.sum_le ma mb) (add_le_prod r.pu r.pj)

theorem sharp : m^2*a*b ≤ (d+2)*(d+2+m) := by
  by_cases low : m*a ≤ 2 ∨ m*b ≤ 2
  · exact (r.small_min low).le
  exact Nat.le_of_mul_le_mul_left
    (r.scale.1.trans (r.comparison (by omega) (by omega)).1) (Nat.mul_pos r.pu r.pj)

theorem boundary (e : m^2*a*b = (d+2)*(d+2+m)) : u = 1 ∧ j = 1 ∧ v = 1 := by
  have large : ¬(m*a ≤ 2 ∨ m*b ≤ 2) := fun h => (r.small_min h).ne e
  have ⟨le,eq⟩ := r.comparison (by omega) (by omega)
  have sc := r.scale.1
  rw [e] at sc
  have sum := eq (le_antisymm le sc)
  have := r.pu
  have := r.pj
  exact ⟨by omega,by omega,r.scale.2 (by rw [e]; exact le_antisymm sc le)⟩

theorem equality : m^2*a*b = (d+2)*(d+2+m) ↔
    a = b+1 ∧ s+1 = m*a*b ∧ d+2 = m*b := by
  constructor
  · intro e
    obtain ⟨u1,j1,v1⟩ := r.boundary e
    have lab := r.label
    have bal := r.balance
    have shift := r.shift
    rw [j1,u1,v1,mul_one,mul_one] at lab
    rw [j1,u1,v1,mul_one,mul_one] at bal
    exact ⟨lab,by rwa [u1,mul_one] at shift,by omega⟩
  · rintro ⟨e,_,f⟩
    rw [e,f]; ring

theorem part (ge : 4 ≤ m) : b*u*v ≤ d := by
  have := lower r.pb r.pu r.pv r.pa r.label
  have h := Nat.mul_le_mul_right v (Nat.mul_le_mul_right u (Nat.mul_le_mul_right b ge))
  have := r.balance
  omega

end Normal

theorem Hit.sharp (f : Hit m p a b s) (hp : 1 < p) (hd : p = 1+m*a*b*d) :
    m^2*a*b ≤ (d+2)*(d+2+m) ∧
    (m^2*a*b = (d+2)*(d+2+m) ↔ a = b+1 ∧ s+1 = m*a*b ∧ d+2 = m*b) := by
  obtain ⟨c,d',u,v,j,r⟩ := f.normal hp
  have pos : 0 < m*a*b := Nat.mul_pos (Nat.mul_pos f.pm f.pa) f.pb
  obtain rfl := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel (hd.symm.trans r.input))
  exact ⟨r.sharp,r.equality⟩

/-- Equality is attained for every m and every b with mb≥3. No
primality assertion is needed for this polynomial family. -/
theorem attain (pm : 0 < m) (pb : 0 < b) (big : 3 ≤ m*b) :
    ∃ p s d, 1 < p ∧ Hit m p (b+1) b s ∧ p = 1+m*(b+1)*b*d ∧
      m^2*(b+1)*b = (d+2)*(d+2+m) := by
  let d := m*b-2
  let s := m*(b+1)*b-1
  let c := m*(b+1)*b-(b+1+b)
  let p := 1+m*(b+1)*b*d
  have le : 3*(b+1) ≤ m*(b+1)*b := by
    rw [mul_right_comm m (b+1)]
    exact Nat.mul_le_mul_right _ big
  have pos : 0 < d := by unfold d; omega
  have cop : (b+1).Coprime b := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have r : Normal m p (b+1) b s c d 1 1 1 :=
    ⟨pm,by omega,pb,cop,by unfold c; omega,pos,by decide,by decide,by decide,rfl,
      by unfold s; omega,by rw [mul_one]; unfold c; omega,by rw [mul_one,mul_one],
      by rw [mul_one,mul_one]; unfold d; omega⟩
  exact ⟨p,s,d,Nat.lt_add_of_pos_right (by positivity),r.hit,rfl,
    r.equality.mpr ⟨rfl,by unfold s; omega,by unfold d; omega⟩⟩

end ErdosStraus.Flip
