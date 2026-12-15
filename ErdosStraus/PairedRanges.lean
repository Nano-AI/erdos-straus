module

public import ErdosStraus.Paired
public import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Disjoint

/-! Separation for the two triples with a = 2 and c = 3.
Scale all six denominators by 24 to avoid division. -/
public section
namespace ErdosStraus.PairedRanges

def X (p q : ℕ) := 6*(p+q)
def x (p b : ℕ) := 2*(3*p+2+b)
def y (p q : ℕ) := 6*(p*q+p)
def Y (p b : ℕ) := 2*(3*p+2+p*b)
def z (p b : ℕ) := 3*(p*(3*p+2)+p*b)
def Z (p b : ℕ) := 3*(p*(3*p+2)+p*(p*b))

/-- Match each scaled quantity with the formula in paired_formulas. -/
theorem scaled {p q b d k : ℕ} (modulus : 24*d = q+1)
    (factor : q*b = 3*p+2) (cong : p = 24*k+1) :
    X p q = 24*(2*3*(d+k)) ∧ x p b = 24*(2*b*d) ∧ y p q = 24*(p*(2*3*d)) ∧
    Y p b = 24*(2*b*(d+k)) ∧ z p b = 24*(p*(b*3*d)) ∧ Z p b = 24*(p*(b*3*(d+k))) := by
  have e : 24*(d+k) = p+q := by omega
  have h : 3*p+2+b = 24*d*b := by rw [modulus,add_one_mul,factor]
  have g : 3*p+2+p*b = 24*(d+k)*b := by rw [e,add_mul,factor,add_comm]
  have a : p*q+p = p*(24*d) := by rw [modulus]; ring
  unfold X x y Y z Z
  rw [← mul_add,← mul_add p (3*p+2) (p*b),h,g,a]
  constructor
  · omega
  repeat' first | constructor | ring

@[expose] def row (p q b : ℕ) : Finset ℕ := {X p q, x p b, y p q, Y p b, z p b, Z p b}

private theorem bounds {p q b Q : ℕ} (large : 4*Q^2 < p) (lo : 23 ≤ q)
    (hi : q ≤ Q) (eq : q*b = 3*p+2) : 12*Q < b ∧ b < p := by
  constructor
  · by_contra! h
    have := Nat.mul_le_mul hi h
    rw [show Q*(12*Q) = 3*(4*Q^2) by ring] at this
    omega
  · have := Nat.mul_le_mul_right b lo
    omega

/-- Even between different rows the six columns occupy disjoint intervals. -/
theorem cross {p q b r c Q : ℕ} (large : 4*Q^2 < p)
    (lq : 23 ≤ q) (hq : q ≤ Q) (eq : q*b = 3*p+2)
    (lr : 23 ≤ r) (hr : r ≤ Q) (er : r*c = 3*p+2) :
    X p q < x p c ∧ x p b < y p r ∧ y p q < Y p c ∧ Y p b < z p c ∧ z p b < Z p c := by
  obtain ⟨_,bp⟩ := bounds large lq hq eq
  obtain ⟨cl,cp⟩ := bounds large lr hr er
  have pp : 0 < p := by omega
  have l := Nat.mul_le_mul_left p lr
  have m := Nat.mul_lt_mul_of_pos_left (show 3*(q+1) < c by omega) pp
  have n := Nat.mul_lt_mul_of_pos_left bp pp
  have o := Nat.mul_lt_mul_of_pos_left (show b < p*c from
    bp.trans_le (Nat.le_mul_of_pos_right _ (by omega))) pp
  rw [mul_comm p 23] at l
  rw [mul_left_comm p 3,mul_add,mul_one] at m
  unfold X x y Y z Z
  rw [show p*(3*p+2) = 3*(p*p)+2*p by ring]
  omega

/-- The rows for two different divisors have no entry in common. -/
theorem rows_disjoint {p q b r c Q : ℕ} (large : 4*Q^2 < p)
    (lq : 23 ≤ q) (hq : q ≤ Q) (eq : q*b = 3*p+2)
    (lr : 23 ≤ r) (hr : r ≤ Q) (er : r*c = 3*p+2) (lt : q < r) :
    Disjoint (row p q b) (row p r c) := by
  have pp : 0 < p := by omega
  have cb : c < b := by
    by_contra! h
    have cp : 0 < c := Nat.pos_of_mul_pos_left (show 0 < r*c by omega)
    have := Nat.mul_le_mul_left q h
    have := Nat.mul_lt_mul_of_pos_right lt cp
    omega
  have a := cross large lq hq eq lq hq eq
  have d := cross large lr hr er lr hr er
  have e := cross large lq hq eq lr hr er
  have f := cross large lr hr er lq hq eq
  have mono : X p q < X p r ∧ x p c < x p b ∧ y p q < y p r ∧
      Y p c < Y p b ∧ z p c < z p b ∧ Z p c < Z p b := by
    have j := Nat.mul_lt_mul_of_pos_left cb pp
    have := Nat.mul_lt_mul_of_pos_left j pp
    have := Nat.mul_lt_mul_of_pos_left lt pp
    unfold X x y Y z Z
    omega
  rw [Finset.disjoint_left]
  intro n s t
  simp only [row,Finset.mem_insert,Finset.mem_singleton] at s t
  omega

end ErdosStraus.PairedRanges
