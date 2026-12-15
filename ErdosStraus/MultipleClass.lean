module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
The multiple p·k in a Type I solution is recognizable from its
residue modulo p². The proof works for any numerator m.
-/
public section
namespace ErdosStraus
variable {m p x y k t : ℕ}

theorem single_multiple_class (hp : p.Prime) (nx : ¬p ∣ x) (ny : ¬p ∣ y)
    (eq : m*x*y*(p*k) = p*(y*(p*k)+x*(p*k)+x*y)) :
    m*k ≡ 1 [MOD p] := by
  have cop := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ x*y from fun h =>
    (hp.dvd_mul.mp h).elim nx ny)
  have h : m*k*(x*y) = 1*(x*y)+p*(k*(y+x)) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = m*x*y*(p*k) := by ring
      _ = _ := eq
      _ = _ := by ring
  apply Nat.ModEq.cancel_right_of_coprime cop
  rw [h]
  exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm

theorem double_multiple_class (hp : p.Prime) (nx : ¬p ∣ x)
    (eq : m*x*(p*t)*(p*k) = p*((p*t)*(p*k)+x*(p*k)+x*(p*t))) :
    ¬m*k ≡ 1 [MOD p] := by
  intro congr
  have h : m*k*(x*t) = 1*(x*t)+(p*t+x)*k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
    calc
      _ = m*x*(p*t)*(p*k) := by ring
      _ = _ := eq
      _ = _ := by ring
  have dv : p ∣ (p*t+x)*k := by
    have c := congr.mul_right (x*t)
    rw [h] at c
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (1*(x*t))
      (by rwa [add_zero]))
  rcases hp.dvd_mul.mp dv with sum|dk
  · exact nx ((Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr sum)
  · exact hp.not_dvd_one ((congr.dvd_iff (dvd_refl p)).mp (Nat.dvd_mul_left_of_dvd dk m))

/-- No p-multiple can occur in solutions of both types, even in
different positions and without any size restriction. -/
theorem incompatible_multiples {u v l : ℕ} (hp : p.Prime)
    (nx : ¬p ∣ x) (ny : ¬p ∣ y) (nu : ¬p ∣ u)
    (one : m*x*y*(p*k) = p*(y*(p*k)+x*(p*k)+x*y))
    (two : m*u*(p*v)*(p*l) = p*((p*v)*(p*l)+u*(p*l)+u*(p*v))) :
    p*k ≠ p*l := by
  intro same
  obtain rfl := Nat.eq_of_mul_eq_mul_left hp.pos same
  exact double_multiple_class hp nu two (single_multiple_class hp nx ny one)

end ErdosStraus
