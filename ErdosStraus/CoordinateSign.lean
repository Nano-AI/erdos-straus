module

public import ErdosStraus.Coordinate
public import ErdosStraus.Contradiction
import Mathlib.Data.Int.ModEq

/-!
Jacobi restrictions on any entry in a three-unit-fraction representation.
The input may be composite. We impose no coprimality conditions on the two
other entries. All signs here are Jacobi symbols, including at composite moduli.
-/
public section
namespace ErdosStraus.Coordinate
open scoped NumberTheorySymbols
variable {N q w y z B T r s : ℕ}

/-- Positive local signs at all prime divisors give a positive global sign. -/
theorem positive_right {a : ℤ} (hn : 0 < N)
    (loc : ∀ r : ℕ, r.Prime → r ∣ N → J(a | r) = 1) : J(a | N) = 1 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N = 1
    · simp [h]
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd h
    have jr := loc r hr dr
    obtain ⟨v,rfl⟩ := dr
    have hv := Nat.pos_of_mul_pos_left hn
    have lt : v < r*v := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hv
    rw [jacobiSym.mul_right' a hr.ne_zero hv.ne',jr,one_mul]
    exact ih v lt hv fun t ht d => loc t ht (dvd_trans d (Nat.dvd_mul_left _ _))

theorem positive_left (hn : 0 < N)
    (loc : ∀ r : ℕ, r.Prime → r ∣ N → J((r : ℤ) | q) = 1) : J((N : ℤ) | q) = 1 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N = 1
    · simp [h]
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd h
    have jr := loc r hr dr
    obtain ⟨v,rfl⟩ := dr
    have hv := Nat.pos_of_mul_pos_left hn
    have lt : v < r*v := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hv
    rw [Nat.cast_mul,jacobiSym.mul_left,jr,one_mul]
    exact ih v lt hv fun t ht d => loc t ht (dvd_trans d (Nat.dvd_mul_left _ _))

/-- A split at a numerator congruent to three modulo four requires a negative
prime factor of the denominator whenever the denominator has positive sign. -/
theorem negative_of_split (hq : q%4 = 3) (hb : 0 < B) (hy : 0 < y) (hz : 0 < z)
    (bal : q*y*z = B*(y+z)) (unit : J((B : ℤ) | q) = 1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ B ∧ J((r : ℤ) | q) = -1 := by
  have by' : B < q*y := Nat.lt_of_mul_lt_mul_right (a := z) (by
    rw [bal]; exact Nat.mul_lt_mul_of_pos_left (by omega) hb)
  have bz : B < q*z := Nat.lt_of_mul_lt_mul_right (a := y) (by
    rw [mul_right_comm,bal]; exact Nat.mul_lt_mul_of_pos_left (by omega) hb)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le by'.le
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le bz.le
  have de : d*e = B^2 := by
    have f : (B+d)*(B+e) = B*((B+d)+(B+e)) := by
      rw [← hd,← he]
      calc
        _ = q*(q*y*z) := by ring
        _ = _ := by rw [bal]; ring
    ring_nf at f ⊢
    omega
  have sym : J((d : ℤ) | q) = J(-(B : ℤ) | q) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -(B : ℤ)-d = -↑(B+d : ℕ) by push_cast; ring,dvd_neg]
    exact_mod_cast (show q ∣ B+d from ⟨y,hd.symm⟩)
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four hq,
      unit,mul_one] at sym
  obtain ⟨r,hr,neg,dr⟩ := nonresidue_prime_factor (by omega) sym
  exact ⟨r,hr,hr.dvd_of_dvd_pow (dvd_trans dr (show d ∣ B^2 from ⟨e,de.symm⟩)),neg⟩

/-- If all prime factors of the first part of B have positive sign, the
second part must have a negative prime factor. -/
theorem negative_in_second (hq : q%4 = 3) (hn : 0 < N) (ht : 0 < T)
    (hy : 0 < y) (hz : 0 < z) (bal : q*y*z = N*T*(y+z))
    (loc : ∀ r : ℕ, r.Prime → r ∣ N → J((r : ℤ) | q) = 1)
    (unit : J((T : ℤ) | q) = 1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ T ∧ J((r : ℤ) | q) = -1 := by
  have j : J(((N*T : ℕ) : ℤ) | q) = 1 := by
    rw [Nat.cast_mul,jacobiSym.mul_left,positive_left hn loc,unit,one_mul]
  obtain ⟨r,hr,d,neg⟩ := negative_of_split hq (Nat.mul_pos hn ht) hy hz bal j
  refine ⟨r,hr,(hr.dvd_mul.mp d).resolve_left ?_,neg⟩
  intro dr
  rw [loc r hr dr] at neg
  contradiction

/-- Two negative prime factors, allowing a repeated factor. The product
divisibility records the multiplicity in that case. -/
@[expose] def TwoNegative (N T : ℕ) : Prop :=
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r*s ∣ T ∧
    J((r : ℤ) | N) = -1 ∧ J((s : ℤ) | N) = -1

theorem two_of_positive (ht : 0 < T) (h : J((T : ℤ) | N) = 1)
    (hr : r.Prime) (dr : r ∣ T) (neg : J((r : ℤ) | N) = -1) :
    TwoNegative N T := by
  obtain ⟨v,rfl⟩ := dr
  rw [Nat.cast_mul,jacobiSym.mul_left,neg,neg_one_mul] at h
  obtain ⟨s,hs,ns,d⟩ := nonresidue_prime_factor (Nat.pos_of_mul_pos_left ht)
    (show J((v : ℤ) | N) = -1 by omega)
  exact ⟨r,s,hr,hs,Nat.mul_dvd_mul_left r d,neg,ns⟩

theorem TwoNegative.not_square (neg : TwoNegative N T) (sq : N = s^2) : False := by
  obtain ⟨r,_,_,_,_,n,_⟩ := neg
  rw [sq,jacobiSym.pow_right] at n
  have := sq_nonneg J((r : ℤ) | s)
  omega

theorem sign_add {a b : ℕ} (d : r ∣ a) :
    J(((a+b : ℕ) : ℤ) | r) = J((b : ℤ) | r) := by
  symm
  apply jacobiSym.mod_left'
  apply Int.modEq_iff_dvd.mpr
  rw [Nat.cast_add,add_sub_cancel_right]
  exact_mod_cast d

/-- A coordinate locally positive at every prime of N must itself contain
two prime nonresidues modulo N. -/
theorem Occurs.locally_positive (o : Occurs N w) (hm : N%4 = 1)
    (loc : ∀ r : ℕ, r.Prime → r ∣ N → r%4 = 1 ∧ J((w : ℤ) | r) = 1) :
    TwoNegative N w := by
  have hn : 0 < N := by omega
  obtain ⟨q,hs⟩ := Nat.exists_eq_add_of_le (o.lower hn).le
  obtain ⟨hw,y,z,hy,hz,eq⟩ := o
  have j := positive_right hn (a := w) fun r hr d => (loc r hr d).2
  have signs (r : ℕ) (hr : r.Prime) (d : r ∣ N) : J((r : ℤ) | q) = 1 := by
    obtain ⟨one,pos⟩ := loc r hr d
    rw [jacobiSym.quadratic_reciprocity_one_mod_four one (Nat.odd_iff.mpr (by omega)),
        ← sign_add (b := q) d,← hs,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),pos,one_mul]
  have j' : J((w : ℤ) | q) = 1 := by
    rw [transfer hm hs hw (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)),j]
  obtain ⟨r,hr,dr,neg⟩ := negative_in_second (by omega) hn hw hy hz
    (slice_equation hs eq) signs j'
  rw [transfer_prime hm hs hr dr] at neg
  exact two_of_positive hw j hr dr neg

end ErdosStraus.Coordinate
