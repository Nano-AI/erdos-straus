module

public import ErdosStraus.Coordinate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Suppose one coordinate x lies within H/E of C p/E, with small
coefficients and 4C > E. The offset D may have either sign. A large
prime forces an exact polynomial continuation in the one-multiple case.
-/
public section
namespace ErdosStraus.Coordinate

/-- A = 4C − E measures the distance of the proposed slope from 1/4. -/
structure Line (p x q H : ℕ) where
  C : ℕ
  E : ℕ
  A : ℕ
  D : ℤ
  denom : 0 < E
  away : 0 < A
  csmall : C ≤ H
  esmall : E ≤ H
  dsmall : D.natAbs ≤ H
  slope : A+E = 4*C
  shift : 4*x = p+q
  fit : (E : ℤ)*x = (C : ℤ)*p+D

variable {p x q H : ℕ}
namespace Line
variable (r : Line p x q H)

theorem x_eq : (r.A : ℤ)*x+r.D = (r.C : ℤ)*q := by
  have a : (r.A : ℤ)+r.E = 4*r.C := by exact_mod_cast r.slope
  have b : 4*(x : ℤ) = p+(q : ℤ) := by exact_mod_cast r.shift
  linear_combination (x : ℤ)*a + (r.C : ℤ)*b - r.fit

theorem p_eq : (r.A : ℤ)*p+4*r.D = (r.E : ℤ)*q := by
  have a : (r.A : ℤ)+r.E = 4*r.C := by exact_mod_cast r.slope
  have b : 4*(x : ℤ) = p+(q : ℤ) := by exact_mod_cast r.shift
  linear_combination (p : ℤ)*a + (r.E : ℤ)*b - 4*r.fit

theorem x_le (hq : 0 < q) : r.A*x ≤ 2*H*q := by
  have e := r.x_eq
  have s := r.dsmall
  have b : r.A*x ≤ r.C*q+H := by
    have b : (r.A : ℤ)*x ≤ (r.C : ℤ)*q+H := by omega
    exact_mod_cast b
  have := Nat.mul_le_mul_right q r.csmall
  have := Nat.le_mul_of_pos_right H hq
  rw [show 2*H*q = 2*(H*q) by ring]
  omega

include r in
theorem q_large (big : 300*H^5 < p) : 260*H^4 < q := by
  have e := r.p_eq
  have s := r.dsmall
  have ap : r.A*p ≤ r.E*q+4*H := by
    have ap : (r.A : ℤ)*p ≤ (r.E : ℤ)*q+4*H := by omega
    exact_mod_cast ap
  have hh := r.denom.trans_le r.esmall
  have hi := Nat.le_self_pow (show 5 ≠ 0 by decide) H
  by_contra! low
  have f := Nat.mul_le_mul r.esmall low
  rw [show H*(260*H^4)=260*H^5 by ring] at f
  have := Nat.le_mul_of_pos_left p r.away
  omega

include r in
theorem j_small {j : ℕ} (hq : 0 < q) (le : q*j ≤ 2*x) : j ≤ 4*H := by
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    _ ≤ r.A*(q*j) := Nat.le_mul_of_pos_left _ r.away
    _ ≤ r.A*(2*x) := Nat.mul_le_mul_left _ le
    _ = 2*(r.A*x) := by ring
    _ ≤ 2*(2*H*q) := Nat.mul_le_mul_left _ (r.x_le hq)
    _ = _ := by ring

end Line
namespace Pair
variable (s : Pair p x q) (r : Line p x q H)

/-- The companion offset belongs to the other denominator coprime to p. -/
def offset := (r.A : ℤ)*s.y - (r.C : ℤ)*p

theorem offset_eq :
    (q : ℤ)*s.offset r = (r.A : ℤ)*s.l - p*r.D := by
  have h : (q : ℤ)*s.y = (p : ℤ)*x+s.l := by exact_mod_cast s.cross
  unfold offset
  linear_combination (r.A : ℤ)*h + (p : ℤ)*r.x_eq

theorem determinant :
    (r.A : ℤ)^2*s.l+4*r.D^2 = q*((r.A : ℤ)*s.offset r + (r.E : ℤ)*r.D) := by
  linear_combination -(r.A : ℤ)*s.offset_eq r + r.D*r.p_eq

theorem difference_dvd : s.l ∣ (r.D-s.offset r).natAbs^2 := by
  have f : 4*(x : ℤ) = p+(q : ℤ) := by exact_mod_cast r.shift
  have h : (r.D-s.offset r)*p = (r.A : ℤ)*s.l-4*s.offset r*x := by
    linear_combination s.offset_eq r + s.offset r*f
  obtain ⟨b,hb⟩ := s.div
  have g : (x : ℤ)^2 = (s.l : ℤ)*b := by exact_mod_cast hb
  have div : (s.l : ℤ) ∣ ((r.D-s.offset r)*p)^2 := by
    rw [h]
    refine ⟨(r.A : ℤ)^2*s.l-8*r.A*s.offset r*x+16*s.offset r^2*b,?_⟩
    linear_combination 16*s.offset r^2*g
  rw [Int.natCast_dvd,Int.natAbs_pow,Int.natAbs_mul,mul_pow] at div
  exact (s.cop.symm.pow_right 2).dvd_of_dvd_mul_right div

private theorem det_le (hq : 0 < q) {J : ℕ}
    (h : r.A^2*s.l+4*r.D.natAbs^2 = q*J) : J ≤ 12*H^2 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hq 2)
  calc
    _ = (q*J)*q := by ring
    _ = r.A^2*(s.l*q)+4*r.D.natAbs^2*q := by rw [← h]; ring
    _ ≤ r.A^2*(2*x^2)+4*H^2*q := Nat.add_le_add (Nat.mul_le_mul_left _ s.bound)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.dsmall _)))
    _ = 2*(r.A*x)^2+4*H^2*q := by ring
    _ ≤ 2*(2*H*q)^2+4*H^2*q^2 := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r.x_le hq) _))
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
    _ = _ := by ring

/-- Unless the offsets agree, the shift is at most 260 H⁴. -/
theorem offset_rigid (big : 300*H^5 < p) : s.offset r = r.D := by
  have hi := r.q_large big
  have hq : 0 < q := by omega
  let j := (r.A : ℤ)*s.offset r + (r.E : ℤ)*r.D
  have det : (r.A : ℤ)^2*s.l+4*r.D^2 = q*j := s.determinant r
  have pos : 0 < (q : ℤ)*j := by
    rw [← det]
    have := r.away
    have := s.pos
    positivity
  have hj : 0 < j := pos_of_mul_pos_right pos (by positivity)
  let J := j.toNat
  have je : (J : ℤ) = j := Int.toNat_of_nonneg hj.le
  have h : r.A^2*s.l+4*r.D.natAbs^2 = q*J := by
    rw [← Int.natAbs_sq r.D,← je] at det
    exact_mod_cast det
  have le := s.det_le r hq h
  have dist : r.A*(r.D-s.offset r).natAbs ≤ 16*H^2 := by
    have a : (r.A : ℤ)+r.E = 4*r.C := by exact_mod_cast r.slope
    have eq : (r.A : ℤ)*(r.D-s.offset r) = 4*r.C*r.D - J := by
      rw [je]
      unfold j
      linear_combination r.D*a
    calc
      _ = (4*(r.C : ℤ)*r.D - J).natAbs := by rw [← eq,Int.natAbs_mul]; rfl
      _ ≤ (4*(r.C : ℤ)*r.D).natAbs + (J : ℤ).natAbs := Int.natAbs_sub_le _ _
      _ = 4*r.C*r.D.natAbs+J := by rw [Int.natAbs_mul,Int.natAbs_mul]; rfl
      _ ≤ 4*H*H+12*H^2 := Nat.add_le_add (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ r.csmall) r.dsmall) le
      _ = _ := by ring
  by_contra ne
  have nonzero : 0 < (r.D-s.offset r).natAbs :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))
  have small := Nat.le_of_dvd (pow_pos nonzero 2) (s.difference_dvd r)
  have jpos : 0 < J := by omega
  have f : q ≤ 260*H^4 := by
    calc
      _ ≤ q*J := Nat.le_mul_of_pos_right _ jpos
      _ = _ := h.symm
      _ ≤ r.A^2*(r.D-s.offset r).natAbs^2 + 4*H^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ small)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.dsmall _))
      _ = (r.A*(r.D-s.offset r).natAbs)^2 + 4*H^2 := by rw [mul_pow]
      _ ≤ (16*H^2)^2+4*H^4 := Nat.add_le_add (Nat.pow_le_pow_left dist _)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (r.denom.trans_le r.esmall) (by decide)))
      _ = _ := by ring
  omega

/-- The two nonmultiples have the same numerator after clearing the
two fixed slopes. The scaled multiple Z then satisfies 4 D Z = E x. -/
theorem rigid (hx : 0 < x) (big : 300*H^5 < p) :
    ∃ d : ℕ, 0 < d ∧ r.D = d ∧ r.A*s.y = r.C*p+d ∧
      r.A*s.l = 4*d*x ∧ 4*d*s.Z = r.E*x := by
  have eq := s.offset_rigid r big
  have u := s.offset_eq r
  rw [eq] at u
  have f : 4*(x : ℤ) = p+(q : ℤ) := by exact_mod_cast r.shift
  have d_eq : (r.A : ℤ)*s.l=4*r.D*x := by
    linear_combination -u - r.D*f
  have hpos : 0 < 4*r.D*x := by
    rw [← d_eq]
    have := r.away
    have := s.pos
    positivity
  have dpos : 0 < r.D := by
    have := pos_of_mul_pos_left hpos (by positivity)
    omega
  let d := r.D.toNat
  have hd : r.D = (d : ℤ) := (Int.toNat_of_nonneg dpos.le).symm
  have L : r.A*s.l = 4*d*x := by rw [hd] at d_eq; exact_mod_cast d_eq
  have Y : r.A*s.y = r.C*p+d := by
    unfold offset at eq
    rw [hd,sub_eq_iff_eq_add,add_comm] at eq
    exact_mod_cast eq
  have X : r.E*x = r.C*p+d := by
    have fit := r.fit
    rw [hd] at fit
    exact_mod_cast fit
  refine ⟨d,by omega,hd,Y,L,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hx
  calc
    _ = (4*d*x)*s.Z := by ring
    _ = x*(r.A*s.y) := by rw [← L,mul_assoc,s.product]; ring
    _ = _ := by rw [Y,X]

end Pair
end ErdosStraus.Coordinate
