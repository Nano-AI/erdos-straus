module

public import ErdosStraus.WindowRigidity
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two families of residue classes at a shared prime. No member is a
projection of an earlier forbidden class involving the same prime. -/
public section
namespace ErdosStraus.Window

variable {a b w r u c D v z s e f : ℕ}

/-- Two short cofactors admitting the same inverse must coincide. -/
theorem short_inverse {x y m : ℕ} (hx : x < m) (hy : y < m)
    (dx : m ∣ r*x+1) (dy : m ∣ r*y+1) : x = y := by
  have a := Nat.dvd_mul_right_of_dvd dx y
  have b := Nat.dvd_mul_right_of_dvd dy x
  rw [show (r*x+1)*y = r*x*y+y by ring] at a
  rw [show (r*y+1)*x = r*x*y+x by ring] at b
  exact (Nat.ModEq.add_left_cancel' (r*x*y)
    (b.modEq_zero_nat.trans a.zero_modEq_nat)).eq_of_lt_of_lt hx hy

/-- The least m with a²b dividing m² is ab for squarefree b. -/
theorem minimal_index (ha : 0 < a) (sq : Squarefree b) (dv : a^2*b ∣ c^2) :
    a*b ∣ c := by
  have ac := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (dvd_trans (dvd_mul_right (a^2) b) dv)
  obtain ⟨t,rfl⟩ := ac
  rw [mul_pow] at dv
  exact Nat.mul_dvd_mul_left _ ((sq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos ha 2) dv))

/-- A direct product witness at index r·a·b. -/
structure Direct (r a b w : ℕ) : Prop where
  prime : r.Prime
  pos : 0 < a
  pos' : 0 < b
  squarefree : Squarefree b
  odd : w%2 = 1
  divides : w ∣ 4*r*(a^2*b)+1
  short : 4*(a^2*b)^2 + (a*b)^2 < w
  gap : Large r w 1 (4*(a*b))

namespace Direct
variable (h : Direct r a b w)
include h

theorem size : 4*(a*b) ≤ 4*(a^2*b) ∧ 4*(a^2*b) < w := by
  have ha := h.pos
  have hb := h.pos'
  have lo := Nat.le_self_pow (by decide : 2 ≠ 0)
  exact ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (lo a)),
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 (lo (a^2*b))) (by have := h.short; omega)⟩

theorem ratio : Ratio w 1 := by
  have ha := h.pos
  have hb := h.pos'
  have hp : 0 < a*b := by positivity
  obtain ⟨l,u⟩ := h.size
  exact ⟨by omega,by decide,Nat.coprime_one_right w,fun _ => h.odd⟩

theorem shift_small : w < r :=
  (h.gap.bounds h.ratio (by have := h.pos; have := h.pos'; positivity)).2.1

/-- Eliminate the case D=r·d when the very same shift occurs. -/
private theorem second_factor {d : ℕ} (dc : d ∣ c) (hc : 0 < c) (less : c < a*b)
    (test : w ∣ 4*(r*c)*(r*d)+1) : False := by
  let m := a^2*b
  have hit : w ∣ 4*r*m+1 := h.divides
  have left := dvd_add (Nat.dvd_mul_left_of_dvd test (4*m^2))
    (Nat.dvd_mul_left_of_dvd hit (c*d))
  rw [show 4*m^2*(4*(r*c)*(r*d)+1)+c*d*(4*r*m+1) =
    (4*r*m+1)*(4*r*m*c*d)+(4*m^2+c*d) by ring] at left
  have div := (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd hit _)).mpr left
  have small : c*d ≤ (a*b)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul less.le ((Nat.le_of_dvd hc dc).trans less.le)
  have ha := h.pos
  have hb := h.pos'
  have pm : 0 < m := by unfold m; positivity
  have low := Nat.le_of_dvd (by positivity) div
  have hi : 4*m^2+(a*b)^2 < w := h.short
  omega

theorem excludes_product (hc : 0 < c) (less : c < a*b)
    (div : D ∣ r*c) (prod : z*v = 4*(r*c)*D+1) (collision : z ≡ w [MOD r]) :
    False := by
  have gap := h.gap.mono (by omega : c ≤ 4*(a*b))
  have eq := (product_rigidity h.prime h.ratio hc gap div prod
    (by simpa only [one_mul] using collision)).2
  have test : w ∣ 4*(r*c)*D+1 := ⟨v,by rw [←prod,eq]⟩
  rcases divisor_cases h.prime div with dc | ⟨d,rfl,dc⟩
  · have small : c*D ≤ (a*b)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul less.le ((Nat.le_of_dvd hc dc).trans less.le)
    have size := h.size.2
    have same := short_inverse (r := 4*r) (by omega : a^2*b < w)
      (by have := h.short; omega : c*D < w) h.divides
      (by rwa [show 4*r*(c*D) = 4*(r*c)*D by ring])
    have dvd : a^2*b ∣ c^2 := by
      rw [same,pow_two]
      exact Nat.mul_dvd_mul_left _ dc
    exact less.not_ge (Nat.le_of_dvd hc (minimal_index h.pos h.squarefree dvd))
  · exact h.second_factor dc hc less test

theorem excludes_split (hu : 0 < u) (less : u < 4*(a*b))
    (eq : 4*s = r*u+1) (prod : e*f = s^2) (collision : 4*e ≡ w [MOD r]) :
    False := by
  have dv := (split_rigidity h.ratio hu (h.gap.mono less.le) eq prod
    (by simpa only [mul_one] using collision)).2.2
  rw [mul_one] at dv
  obtain ⟨lo,hi⟩ := h.size
  have dx : w ∣ r*u+1 := eq ▸ Nat.dvd_mul_left_of_dvd dv 4
  have dy : w ∣ r*(4*(a^2*b))+1 := by rw [show r*(4*(a^2*b)) = 4*r*(a^2*b) by ring]; exact h.divides
  exact (lt_of_lt_of_le less lo).ne (short_inverse (lt_trans (lt_of_lt_of_le less lo) hi) hi dx dy)

end Direct

/-- A split witness at index (r·u+1)/4 with reduced ratio a/b. -/
structure Split (r u a b : ℕ) : Prop where
  prime : r.Prime
  num : 1 < a
  den : 1 < b
  reduced : a.Coprime b
  divides : 4*(a*b) ∣ r*u+1
  short : u < 4*(a*b)
  gap : Large r a b u

namespace Split
variable (h : Split r u a b)
include h

theorem ratio : Ratio a b :=
  ⟨h.num,Nat.zero_lt_of_lt h.den,h.reduced,fun eq => by have := h.den; omega⟩

theorem excludes_product (hc : 0 < c) (less : c ≤ u)
    (div : D ∣ r*c) (prod : z*v = 4*(r*c)*D+1) (collision : b*z ≡ a [MOD r]) :
    False :=
  h.den.ne' (product_rigidity h.prime h.ratio hc (h.gap.mono less) div prod collision).1

theorem excludes_split (hc : 0 < c) (less : c < u)
    (eq : 4*s = r*c+1) (prod : e*f = s^2) (collision : 4*b*e ≡ a [MOD r]) :
    False := by
  have dv := (split_rigidity h.ratio hc (h.gap.mono less.le) eq prod collision).2.2
  have dx : 4*(a*b) ∣ r*c+1 := eq ▸ Nat.mul_dvd_mul_left 4 dv
  exact less.ne (short_inverse (less.trans h.short) h.short dx h.divides)

end Split
end ErdosStraus.Window
