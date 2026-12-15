module

public import ErdosStraus.AllocationPoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Build and distinguish the hits used in the composite counting argument.
Only the two outer parameters d,w need be stored. Integrality of the two
remaining denominators follows by cancellation, including when d is even.
-/
public section
namespace ErdosStraus.Allocation

def factor (u : Factors) (d : ℕ) := u.A*u.C^2*u.G+4*u.L*d

structure Hit (u : Factors) (d w : ℕ) : Prop where
  dp : 0 < d
  wp : 0 < w
  odd : w.Coprime 4
  term : w ∣ factor u d
  step : ∃ X, 4*X = u.B*u.C*u.G+u.S*w ∧ d ∣ X^2
  dw : d.Coprime w
  left : (u.B*u.C*u.G).Coprime (u.S*w)
  right : (u.A*u.C).Coprime (u.B*u.L*d)
  other : u.S.Coprime (u.B*factor u d)
  endB : u.B.Coprime (u.A*u.C*u.S*w)
  endL : u.L.Coprime (u.B*u.C*u.G+u.S*w)

namespace Hit
variable {u : Factors} {d w : ℕ} (h : Hit u d w)
include h

omit h in
private theorem middle {X : ℕ} (eq : 4*X = u.B*u.C*u.G+u.S*w) :
    4*(u.A*u.C*X+u.B*u.L*d) = u.B*factor u d+u.A*u.C*u.S*w := by
  calc
    _ = u.A*u.C*(4*X)+4*u.B*u.L*d := by ring
    _ = _ := by rw [eq]; unfold factor; ring

private theorem units {X K Z : ℕ} (eq : 4*X = u.B*u.C*u.G+u.S*w)
    (k : w*K = u.A*u.C*X+u.B*u.L*d) (z : d*Z = X*K) :
    (u.B*u.C*u.G).Coprime X ∧ (u.A*u.S*u.C).Coprime K ∧ (u.L*u.S*u.B).Coprime Z := by
  have x : (u.B*u.C*u.G).Coprime X := by
    apply Nat.Coprime.of_dvd_right (dvd_mul_left X 4)
    rw [eq,Nat.coprime_self_add_right]; exact h.left
  have sx : u.S.Coprime X := by
    apply Nat.Coprime.of_dvd_right (dvd_mul_left X 4)
    rw [eq,Nat.coprime_add_mul_left_right]
    exact (Nat.coprime_mul_iff_right.mp h.left).1.symm
  have lx : u.L.Coprime X := by
    apply Nat.Coprime.of_dvd_right (dvd_mul_left X 4)
    rw [eq]; exact h.endL
  have bx := (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp x).1).1
  have ac : (u.A*u.C).Coprime K := by
    apply Nat.Coprime.of_dvd_right (dvd_mul_left K w)
    rw [k,Nat.coprime_mul_left_add_right]
    exact h.right
  have mid : 4*(w*K) = u.B*factor u d+u.A*u.C*u.S*w := by
    rw [k]; exact middle (d := d) eq
  have sk : u.S.Coprime K := by
    apply Nat.Coprime.of_dvd_right ((dvd_mul_left K w).trans (dvd_mul_left _ 4))
    rw [mid,show u.A*u.C*u.S*w = u.S*(u.A*u.C*w) by ring,Nat.coprime_add_mul_left_right]
    exact h.other
  have bk : u.B.Coprime K := by
    apply Nat.Coprime.of_dvd_right ((dvd_mul_left K w).trans (dvd_mul_left _ 4))
    rw [mid,Nat.coprime_mul_left_add_right]; exact h.endB
  have lk : u.L.Coprime K := by
    have la := (Nat.coprime_mul_iff_left.mp u.yz).2
    apply Nat.Coprime.of_dvd_right (dvd_mul_left K w)
    rw [k,show u.B*u.L*d = u.L*(u.B*d) by ring,Nat.coprime_add_mul_left_right]
    exact la.mul_right lx
  refine ⟨x,by rw [mul_right_comm u.A]; exact ac.mul_left sk,?_⟩
  apply Nat.Coprime.of_dvd_right (dvd_mul_left Z d)
  rw [z]
  exact ((lx.mul_left sx).mul_left bx).mul_right ((lk.mul_left sk).mul_left bk)

/-- Every arithmetic hit gives an actual solution tagged by its seven
gcd factors. The proof includes both divisions in the construction. -/
theorem realize : ∃ r : Point, r.u = u ∧ r.d = d ∧ r.w = w := by
  obtain ⟨X,eq,sq⟩ := h.step
  have xp : 0 < X := by
    have m := Nat.mul_pos (Nat.mul_pos u.bp u.cp) u.gp
    omega
  obtain ⟨K,k⟩ : w ∣ u.A*u.C*X+u.B*u.L*d := by
    apply h.odd.dvd_of_dvd_mul_left
    rw [middle (d := d) eq]
    exact dvd_add (Nat.dvd_mul_left_of_dvd h.term _) (dvd_mul_left _ _)
  have kp : 0 < K := Nat.pos_of_mul_pos_left (show 0 < w*K by
    rw [←k]
    exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos u.ap u.cp) xp) _)
  obtain ⟨Z,z⟩ : d ∣ X*K := by
    apply h.dw.dvd_of_dvd_mul_left
    rw [mul_left_comm,←k,mul_add]
    apply dvd_add
    · rw [←mul_assoc,mul_right_comm,←pow_two]
      exact Nat.dvd_mul_right_of_dvd sq _
    · exact Nat.dvd_mul_left_of_dvd (dvd_mul_left d _) _
  have zp := Nat.pos_of_mul_pos_left (show 0 < d*Z by rw [←z]; exact Nat.mul_pos xp kp)
  obtain ⟨a,b,c⟩ := h.units eq k.symm z.symm
  exact ⟨⟨u,X,K,Z,w,d,xp,kp,zp,eq,k.symm,z.symm,a,b,c⟩,rfl,rfl,rfl⟩

theorem ordered (low : u.S*w < u.B*u.C*u.G) (high : u.A*u.C^2*u.G < u.L*d) :
    ∃ r : Point, r.u = u ∧ r.d = d ∧ r.w = w ∧ r.x < r.z ∧ r.z < r.y := by
  obtain ⟨r,rfl,rfl,rfl⟩ := h.realize
  exact ⟨r,rfl,rfl,rfl,r.ordered low high⟩

end Hit
end ErdosStraus.Allocation
