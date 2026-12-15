module

public import ErdosStraus.ProductTriple
public import ErdosStraus.MultipleClass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A short product row works in either odd class of p modulo 4.
The residue of the middle denominator recovers the shift in this range. -/
public section
namespace ErdosStraus.Window

structure Point (p : ℕ) where
  w : ℕ
  v : ℕ
  d : ℕ
  x : ℕ
  y : ℕ
  k : ℕ
  lo : 2 < w
  hi : w < p
  dp : 0 < d
  factors : w*v = 4*d+1
  first : 4*x = p+w
  last : 4*k = p*v+1
  middle : d*y = x*k
  square : d ∣ x^2

namespace Point
variable {p d w v s D : ℕ}

/-- Construct the denominators from a witness without a parity
assumption on p. The two divisibilities give all three integers. -/
theorem exists_of_hit (pos : 0 < s) (ds : D ∣ s) (lo : 2 < w) (hi : w < p)
    (factors : w*v = 4*(s*D)+1) (hit : 4*s ∣ p+w) :
    ∃ t : Point p, t.w = w ∧ t.v = v ∧ t.d = s*D := by
  obtain ⟨a,ha⟩ := hit
  let x := s*a
  have first : 4*x = p+w := by rw [ha,mul_assoc]
  have dv : s*D ∣ x^2 := by
    unfold x
    rw [mul_pow,pow_two s]
    exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_left _ ds) _
  have base : 4*(x*v) = p*v+1+4*(s*D) := by
    rw [← mul_assoc,first,add_mul,factors]
    omega
  obtain ⟨k,hk⟩ : 4 ∣ p*v+1 := by omega
  have hk' : w*k = x+p*(s*D) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      _ = w*(4*k) := by ring
      _ = p*(w*v)+w := by rw [←hk]; ring
      _ = _ := by rw [factors,mul_add 4 x,first]; ring
  have co : (s*D).Coprime w := by
    apply Nat.coprime_of_dvd
    intro q pq dd dw
    have whole : q ∣ 4*(s*D)+1 := factors ▸ Nat.dvd_mul_right_of_dvd dw v
    exact pq.ne_one (Nat.eq_one_of_dvd_one
      ((Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd dd 4)).mpr whole))
  have dy : s*D ∣ x*k := by
    apply co.dvd_of_dvd_mul_left
    rw [mul_left_comm,hk',mul_add,← sq]
    exact dvd_add dv (Nat.dvd_mul_left_of_dvd (dvd_mul_left _ _) _)
  obtain ⟨y,hy⟩ := dy
  have dp := Nat.mul_pos pos (Nat.pos_of_dvd_of_pos ds pos)
  exact ⟨⟨w,v,s*D,x,y,k,lo,hi,dp,factors,first,hk.symm,hy.symm,dv⟩,rfl,rfl,rfl⟩

variable (t : Point p)

theorem rep : ProductRep p t.d t.x t.y (p*t.k) := by
  have h : t.w*t.k = t.x+p*t.d := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      _ = t.w*(4*t.k) := by ring
      _ = p*(t.w*t.v)+t.w := by rw [t.last]; ring
      _ = _ := by rw [t.factors,mul_add 4 t.x,t.first]; ring
  exact ⟨t.w,t.k,t.lo,t.hi,t.first,t.square,⟨t.v,t.factors.symm⟩,h,t.middle,rfl⟩

theorem triple (hp : p.Prime) : TypeITriple p t.x t.y (p*t.k) :=
  product_rep_triple hp t.rep

theorem x_lt : t.x < p := by have := t.first; have := t.hi; omega

theorem no_y (hp : p.Prime) : ¬ p ∣ t.y := by
  rcases (t.triple hp).2.2.2.2 with h|h
  · exact (h.2 (dvd_mul_right _ _)).elim
  exact h.1

theorem p_lt_y (big : 16*t.d < p) : p < t.y := by
  have hp : 0 < p := by omega
  have vp : 0 < t.v := Nat.pos_of_mul_pos_left (by rw [t.factors]; omega : 0 < t.w*t.v)
  have a : p < 4*t.x := by have := t.first; have := t.lo; omega
  have b : p < 4*t.k := by
    have := Nat.le_mul_of_pos_right p vp
    have := t.last
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := 16*t.d)
  calc
    _ < p*p := Nat.mul_lt_mul_of_pos_right big hp
    _ < 4*t.x*(4*t.k) := Nat.mul_lt_mul_of_lt_of_lt a b
    _ = _ := by rw [mul_assoc 16 t.d,t.middle]; ring

theorem coprime : t.w.Coprime t.d := by
  apply Nat.coprime_of_dvd
  intro q pq dw dd
  have whole : q ∣ 4*t.d+1 := t.factors ▸ Nat.dvd_mul_right_of_dvd dw t.v
  exact pq.ne_one (Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd dd 4)).mpr whole))

theorem middle_residue : 16*t.d*t.y ≡ t.w [MOD p] := by
  calc
    _ = 4*t.x*(4*t.k) := by rw [mul_assoc 16 t.d,t.middle]; ring
    _ = t.w+p*(p*t.v+1+t.w*t.v) := by rw [t.first,t.last]; ring
    _ ≡ t.w [MOD p] := (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm

/-- Small cross-products make the modular equality of two slopes exact. -/
theorem middle_unique (u : Point p) (h₁ : t.w*u.d < p) (h₂ : u.w*t.d < p)
    (same : t.y = u.y) : t.w = u.w := by
  have e : t.w*u.d ≡ u.w*t.d [MOD p] := by
    calc
      _ ≡ 16*t.d*t.y*u.d [MOD p] := t.middle_residue.symm.mul_right _
      _ = 16*u.d*u.y*t.d := by rw [same]; ring
      _ ≡ u.w*t.d [MOD p] := u.middle_residue.mul_right _
  have eq := e.eq_of_lt_of_lt h₁ h₂
  exact Nat.dvd_antisymm (t.coprime.dvd_of_dvd_mul_right ⟨u.d,eq.symm⟩)
    (u.coprime.dvd_of_dvd_mul_right ⟨t.d,eq⟩)

end Point
end ErdosStraus.Window
