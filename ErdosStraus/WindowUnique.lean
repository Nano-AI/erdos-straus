module

public import ErdosStraus.WindowRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rows at a given prime project injectively to their prime coordinate.
This is what allows counting a hit there as a single Bernoulli trial. -/
public section
namespace ErdosStraus.Window
variable {p r a b c d w z u v : ℕ}

theorem same_factors (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (sb : Squarefree b) (sd : Squarefree d)
    (eq : a^2*b = c^2*d) : a = c ∧ b = d := by
  have h₁ : a*b ∣ c*d := by
    apply minimal_index ha sb
    rw [eq,mul_pow]
    exact Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by decide : 2 ≠ 0))
  have h₂ : c*d ∣ a*b := by
    apply minimal_index hc sd
    rw [←eq,mul_pow]
    exact Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by decide : 2 ≠ 0))
  have m := Nat.dvd_antisymm h₁ h₂
  have ac : a = c := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb)
    calc
      _ = a^2*b := by ring
      _ = c^2*d := eq
      _ = _ := by rw [m]; ring
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha m⟩

theorem Direct.unique (h : Direct r a b w) (g : Direct r c d z)
    (hw : r ∣ p+w) (hz : r ∣ p+z) : w = z ∧ a = c ∧ b = d := by
  have eq := Nat.ModEq.add_left_cancel' p (hw.modEq_zero_nat.trans hz.zero_modEq_nat)
  obtain rfl := eq.eq_of_lt_of_lt h.shift_small g.shift_small
  have u := h.size.2
  have v := g.size.2
  have same := short_inverse (by omega : a^2*b < w) (by omega : c^2*d < w)
    h.divides g.divides
  exact ⟨rfl,same_factors h.pos h.pos' g.pos h.squarefree g.squarefree same⟩

theorem Split.unique (h : Split r u a b) (g : Split r v c d)
    (low : a*d < r) (low' : c*b < r)
    (h₁ : r ∣ p*b+a) (h₂ : r ∣ p*d+c) : a = c ∧ b = d ∧ u = v := by
  have e₁ := Nat.dvd_mul_right_of_dvd h₁ d
  have e₂ := Nat.dvd_mul_right_of_dvd h₂ b
  rw [add_mul] at e₁
  rw [add_mul,mul_right_comm p d b] at e₂
  have eq := (Nat.ModEq.add_left_cancel' (p*b*d)
    (e₁.modEq_zero_nat.trans e₂.zero_modEq_nat)).eq_of_lt_of_lt low low'
  have ac := h.reduced.dvd_of_dvd_mul_right (n := b) (m := c) ⟨d,eq.symm⟩
  have ca := g.reduced.dvd_of_dvd_mul_right (n := d) (m := a) ⟨b,eq⟩
  obtain rfl := Nat.dvd_antisymm ac ca
  obtain rfl := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt h.num) eq
  exact ⟨rfl,rfl,short_inverse h.short g.short h.divides g.divides⟩

end ErdosStraus.Window
