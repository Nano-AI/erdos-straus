module

public import ErdosStraus.PlacementEquation
public import ErdosStraus.Contradiction
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
For *either* placement of the prime, the product of the two
undistinguished parameters has Jacobi symbol −1. An integral complement
requires a prime 3 modulo 4 dividing p+1, even without the target
divisibility condition on that complement.
-/
public section
namespace ErdosStraus.Placement
open scoped NumberTheorySymbols
variable {p h a b c t q : ℕ}

theorem shape_sign (co : b.Coprime c) (d : h ∣ b+c) (hm : h%4 = 3) :
    J(((b*c : ℕ) : ℤ) | h) = -1 := by
  have cb := Nat.Coprime.coprime_dvd_right d (Nat.coprime_self_add_right.mpr co)
  have gc : Int.gcd (b : ℤ) h = 1 := by
    rw [Int.gcd_natCast_natCast]; exact cb.gcd_eq_one
  have j : J(((b*c : ℕ) : ℤ) | h) = J(-((b : ℤ)^2) | h) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -((b : ℤ)^2) - ↑(b*c : ℕ) = -↑(b*(b+c) : ℕ) by push_cast; ring,dvd_neg]
    exact_mod_cast Nat.dvd_mul_left_of_dvd d b
  rw [j,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_three_mod_four hm,jacobiSym.sq_one' gc,mul_one]

theorem divisor_sign (hm : p%4 = 1) (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c)
    (d : h ∣ b+c) (hit : 4*(b*c) ∣ p+h ∨ 4*(b*c) ∣ 1+p*h) :
    J(((b*c : ℕ) : ℤ) | p) = -1 := by
  have ht := Nat.mul_pos hb hc
  rcases hit with ⟨g,e⟩ | ⟨g,e⟩
  · rw [mul_assoc] at e
    have sh : 4*((b*c)*g) = p+h := e.symm
    rw [← transfer hm sh ht (dvd_pow (dvd_mul_right _ _) (by decide : (2 : ℕ) ≠ 0))]
    exact shape_sign co d (by omega)
  · rw [mul_assoc] at e
    have hf : (p*h)%4 = 3 := by omega
    rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod] at hf
    have r := transfer (p := 1) (by decide) e.symm ht
      (dvd_pow (dvd_mul_right _ _) (by decide : (2 : ℕ) ≠ 0))
    rw [jacobiSym.mul_right' _ (by omega : p ≠ 0) (by omega : h ≠ 0),
      shape_sign co d hf,jacobiSym.one_right,mul_neg_one] at r
    omega

theorem target_sign (hm : p%4 = 1) (s : Shape a b c)
    (hit : Hit 4 p 1 a b c ∨ Hit 4 1 p a b c) :
    J(((b*c : ℕ) : ℤ) | p) = -1 := by
  obtain ⟨h,eh⟩ := s.div
  rw [hit_iff s.pa eh,hit_iff s.pa eh,one_mul] at hit
  exact divisor_sign hm s.pb s.pc s.bc ⟨a,by rw [eh,mul_comm]⟩ hit

theorem away_from_one (hm : p%4 = 1) (hq : q.Prime) (odd : Odd q)
    (neg : J((q : ℤ) | p) = -1) (rel : q ∣ p^2-1) :
    q ∣ p+1 ∧ q%4 = 3 := by
  have eq : p^2-1 = (p-1)*(p+1) := by
    obtain ⟨w,e⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
    rw [e,add_tsub_cancel_left]; apply Nat.sub_eq_of_eq_add; ring
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' odd hm] at neg
  rw [eq] at rel
  rcases hq.dvd_mul.mp rel with d | d
  · have j : J((p : ℤ) | q) = J(1 | q) := by
      apply jacobiSym.mod_left'
      apply Int.modEq_iff_dvd.mpr
      rw [show 1-(p : ℤ) = -↑(p-1 : ℕ) by rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring,
        dvd_neg]
      exact_mod_cast d
    rw [j,jacobiSym.one_left] at neg
    contradiction
  · refine ⟨d,?_⟩
    have j : J((p : ℤ) | q) = J(-1 | q) := by
      apply jacobiSym.mod_left'
      apply Int.modEq_iff_dvd.mpr
      rw [show -1-(p : ℤ) = -↑(p+1 : ℕ) by push_cast; ring,dvd_neg]
      exact_mod_cast d
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp odd) with h | h
    · rw [j,jacobiSym.neg _ odd,ZMod.χ₄_nat_one_mod_four h,jacobiSym.one_left] at neg
      contradiction
    · exact h

theorem complementary_factor (hm : p%4 = 1) (ht : 0 < t)
    (j : J((t : ℤ) | p) = -1)
    (small : ∀ q : ℕ, q.Prime → Odd q → q ∣ t → q ∣ p^2-1) :
    ∃ d : ℕ, d ∣ p+1 ∧ d%4 = 3 := by
  by_cases rem : p%8 = 1
  · obtain ⟨q,hq,neg,dq⟩ := nonresidue_prime_factor ht j
    rcases hq.eq_two_or_odd with rfl | oq
    · rw [Nat.cast_two,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₈_nat_eq_if_mod_eight,rem] at neg
      norm_num [show p%2 ≠ 0 by omega] at neg
    · exact ⟨q,away_from_one hm hq (Nat.odd_iff.mpr oq) neg (small q hq (Nat.odd_iff.mpr oq) dq)⟩
  · exact ⟨(p+1)/2,⟨2,by omega⟩,by omega⟩

/-- With no 3 mod 4 divisor in p+1, every target must use an odd
prime nonresidue outside the support of p²−1. -/
theorem outside (hm : p%4 = 1) (fail : ¬∃ d : ℕ, d ∣ p+1 ∧ d%4 = 3)
    (s : Shape a b c) (hit : Hit 4 p 1 a b c ∨ Hit 4 1 p a b c) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ b*c ∧ J((q : ℤ) | p) = -1 ∧ ¬q ∣ p^2-1 := by
  have rem : p%8 = 1 := by
    by_contra bad
    exact fail ⟨(p+1)/2,⟨2,by omega⟩,by omega⟩
  obtain ⟨q,hq,neg,dq⟩ := nonresidue_prime_factor (Nat.mul_pos s.pb s.pc) (target_sign hm s hit)
  rcases hq.eq_two_or_odd with rfl | oq
  · rw [Nat.cast_two,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₈_nat_eq_if_mod_eight,rem] at neg
    norm_num [show p%2 ≠ 0 by omega] at neg
  have odd := Nat.odd_iff.mpr oq
  exact ⟨q,hq,odd,dq,neg,fun d => fail ⟨q,away_from_one hm hq odd neg d⟩⟩

end ErdosStraus.Placement
