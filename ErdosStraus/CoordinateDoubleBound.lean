module

public import ErdosStraus.CoordinateExact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Very large marked entries eliminate representations with two
multiples of the input prime when small integers are residues. -/
public section
namespace ErdosStraus.Coordinate
open scoped NumberTheorySymbols
variable {H p t u x y z q : ℕ}

theorem Double.product_eq (s : Double p x t u q) : s.d*u = x*t := by
  have e := s.balance
  rw [s.off,add_mul,mul_add,add_comm (x*u)] at e
  exact Nat.add_right_cancel e

theorem Double.shift_d_large (s : Double p x t u q) (res : Residues p H)
    (hm : p%4 = 1) : 4*H < q*s.d := by
  by_contra! bad
  have a := res q s.hq ((Nat.le_mul_of_pos_right q s.hd).trans bad)
  have b := res s.d s.hd ((Nat.le_mul_of_pos_left s.d s.hq).trans bad)
  have neg := split_hit_nonresidue hm s.ht ⟨s.d,s.m,s.product,⟨q,s.first.symm⟩⟩
  have e := sign_add (b := 4*s.d) (dvd_refl p)
  rw [← s.first,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat, jacobiSym.mul_left,
    jacobiSym.mul_left,neg,a,b,jacobiSym.at_four (Nat.odd_iff.mpr (by omega))] at e
  contradiction

theorem Double.cubic_bound (s : Double p x t u q) (res : Residues p H)
    (hm : p%4 = 1) (le : t ≤ u) : 2*H*u < p^2 := by
  have sm := s.smaller le
  have xl : x ≤ p := by
    have := Nat.le_mul_of_pos_right q s.ht
    have := s.shift
    omega
  have up : q*s.d*u ≤ 2*p^2 := by
    calc
      _ = x*(q*t) := by rw [mul_assoc,s.product_eq]; ring
      _ ≤ x*(2*x) := Nat.mul_le_mul_left _ sm
      _ = 2*x^2 := by ring
      _ ≤ 2*p^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xl 2)
  have lower := Nat.mul_lt_mul_of_pos_right (s.shift_d_large res hm) s.hu
  rw [mul_assoc] at lower
  rw [mul_assoc]
  omega

theorem two_small (hp : p.Prime) (hm : p%4 = 1) (res : Residues p H)
    (h : Represents p x (p*t) (p*u)) : 2*H*u < p^2 := by
  obtain ⟨q,_,hs⟩ := h.shift_exists hp
  rcases le_total t u with le|le
  · obtain ⟨s⟩ := Double.exists_of_rep hp h hs
    exact s.cubic_bound res hm le
  · obtain ⟨s⟩ := Double.exists_of_rep hp h.flip hs
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (s.cubic_bound res hm le)

theorem no_two_large (hp : p.Prime) (hm : p%4 = 1) (res : Residues p H)
    (h : Represents p x y (p*u)) (large : p^2 ≤ 2*H*u) :
    ¬p ∣ x ∧ ¬p ∣ y := by
  constructor
  · rintro ⟨t,rfl⟩
    exact (two_small hp hm res h.swap).not_ge large
  · rintro ⟨t,rfl⟩
    exact (two_small hp hm res h).not_ge large

end ErdosStraus.Coordinate
