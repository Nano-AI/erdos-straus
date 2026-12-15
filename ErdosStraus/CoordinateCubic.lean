module

public import ErdosStraus.CoordinateTerminal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two smallest positive denominators of the rational slope
lead to impossible terminal congruences, regardless of its numerator. -/
public section
namespace ErdosStraus.Coordinate
variable {H p v T : ℕ} {A B : ℤ}

private theorem factor_bound {h l : ℤ} (a : 0 < h) (b : 0 < l) : h ≤ h*l :=
  le_mul_of_one_le_right a.le (by omega)

namespace Residual
variable (s : Residual p v)
include s

theorem no_integral (res : Residues p H) (lo : 4 ≤ H) (hm : p%4 = 1)
    (pa : 1 ≤ A) (hb : B.natAbs ≤ H) (line : (v : ℤ) = A*p+B) : False := by
  obtain ⟨h,l,ph,pl,prod,_,cong⟩ := s.terminal (g := 1) (c := 1) (r := 4)
    res lo pa hb (by decide) (by decide) (by omega) (one_dvd _) (by simpa)
  have := factor_bound ph pl
  norm_num at prod cong
  omega

theorem no_half (res : Residues p H) (lo : 4 ≤ H) (hm : p%4 = 1)
    (vt : 4*T = p*v+1) (pa : 1 ≤ A) (hb : B.natAbs ≤ H)
    (line : 2*(v : ℤ) = A*p+B) : False := by
  obtain ⟨h,l,ph,pl,prod,root,cong⟩ := s.terminal (g := 2) (c := 1) (r := 2)
    res lo pa hb (by decide) (by decide) (by omega) (one_dvd _) (by simpa)
  have bound := factor_bound ph pl
  norm_num at prod cong
  have one : h = 1 := by omega
  rw [one,mul_one] at root
  rw [one,one_mul] at prod
  have odd : p*v%4 = 3 := by omega
  rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod] at odd
  have pe : (p : ℤ) = 4*(p/4 : ℕ)+1 := by omega
  have mult : A*p = 4*(A*↑(p/4 : ℕ))+A := by
    rw [pe]; ring
  have div : A = 2*(A/2) := by omega
  have mul : A*p = 2*((A/2)*p) := by
    conv => lhs; rw [div]
    ring
  exact s.no_integral (A := A/2) (B := B/2) res lo hm (by omega) (by omega) (by omega)

end Residual

/-- The other two denominators may have either ordering. -/
theorem no_small_slope {x y C : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (res : Residues p H) (lo : 4 ≤ H) (h : Represents p x y (p*T))
    (nx : ¬p ∣ x) (ny : ¬p ∣ y) (vt : 4*T = p*v+1)
    (pc : 0 < C) (small : C ≤ 2) (pa : 1 ≤ A) (hb : B.natAbs ≤ H)
    (line : (C : ℤ)*v = A*p+B) : False := by
  have ex : Nonempty (Residual p v) := by
    rcases le_total x y with le | le
    · exact residual_of_rep hp hm le h nx ny vt
    · exact residual_of_rep hp hm le h.swap ny nx vt
  obtain ⟨s⟩ := ex
  rcases (show C = 1 ∨ C = 2 by omega) with rfl|rfl
  · exact s.no_integral res lo hm pa hb (by simpa using line)
  · exact s.no_half res lo hm vt pa hb (by simpa using line)

end ErdosStraus.Coordinate
