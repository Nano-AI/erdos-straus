module

public import ErdosStraus.Depth
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Int.ModEq
public import ErdosStraus.FirstFour
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! A cheap necessary condition before factoring p² + 4l. -/
public section
namespace ErdosStraus
open scoped NumberTheorySymbols

-- A prime factor q of l also divides x. Thus a = 4x-p is the negative of
-- p modulo q. For q odd the two signs from quadratic reciprocity cancel.
theorem transfer_prime {p a x q : ℕ} (hp : p%4 = 1) (hs : 4*x = p+a)
    (hq : q.Prime) (div : q ∣ x) : J((q : ℤ) | a) = J((q : ℤ) | p) := by
  have ha : a%4 = 3 := by omega
  have oa : Odd a := Nat.odd_iff.mpr (by omega)
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  rcases hq.eq_two_or_odd with rfl | oq
  · rw [Nat.cast_two,jacobiSym.at_two oa,jacobiSym.at_two op,
        ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have eq : J((a : ℤ) | q) = J(-(p : ℤ) | q) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    have h : q ∣ p+a := by rw [← hs]; exact Nat.dvd_mul_left_of_dvd div 4
    rw [show -(p : ℤ) - a = -↑(p+a) by push_cast; ring, dvd_neg]
    exact_mod_cast h
  have odd := Nat.odd_iff.mpr oq
  rw [← jacobiSym.quadratic_reciprocity_if oq (Nat.odd_iff.mp oa),
      jacobiSym.quadratic_reciprocity_one_mod_four' odd hp,eq,jacobiSym.neg _ odd]
  rcases Nat.odd_mod_four_iff.mp oq with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h,one_mul,ite_eq_right (by omega)]
  · rw [ZMod.χ₄_nat_three_mod_four h,neg_one_mul,ite_eq_left ⟨h,ha⟩,neg_neg]

theorem transfer {p a x l : ℕ} (hp : p%4 = 1) (hs : 4*x = p+a)
    (hl : 0 < l) (dl : l ∣ x^2) : J((l : ℤ) | a) = J((l : ℤ) | p) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases h : l = 1
    · simp [h]
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd h
    have dx := hq.dvd_of_dvd_pow (dvd_trans dq dl)
    obtain ⟨r,rfl⟩ := dq
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by simp [h] at hl)
    have lt : r < q*r := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hr
    have dr := dvd_trans (Nat.dvd_mul_left r q) dl
    rw [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_left,
        transfer_prime hp hs hq dx, ih r lt hr dr]

/-- For a prime p = 1 mod 4, l below p must be a quadratic nonresidue
for the fourth test to succeed. The converse is not asserted. -/
theorem pair_nonresidue {p l : ℕ} (hp : p.Prime) (hmod : p%4 = 1)
    (hl : 0 < l) (lp : l < p) (hit : PairRoute p l) : J((l : ℤ) | p) = -1 := by
  obtain ⟨x,y,hx,hxy,hf,hd,_⟩ := hit
  have eq := (pair_eq hx (by omega : p < 4*y)).mp hf
  have cp := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hl lp)
  rw [mul_assoc] at hd
  have prod := cp.symm.dvd_of_dvd_mul_left hd
  have sum : l ∣ x+y := cp.symm.dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left (dvd_refl l)).mpr (by
      rw [← eq,mul_assoc]; exact Nat.dvd_mul_left_of_dvd prod 4))
  have dx : l ∣ x^2 := (Nat.dvd_add_iff_left prod).mpr (by
    rw [pow_two,← mul_add]; exact Nat.dvd_mul_left_of_dvd sum x)
  let a := 4*x-p
  have hs : 4*x = p+a := by unfold a; omega
  have ha : a%4 = 3 := by omega
  have oa : Odd a := Nat.odd_iff.mpr (by omega)
  have dvd : a ∣ p^2+4*l := ⟨4*y-p,hf.symm⟩
  have cop : p.Coprime a := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have d := (Nat.dvd_add_iff_right (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))).mpr
      (dvd_trans h dvd)
    rcases hp.dvd_mul.mp d with h4 | h'
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega) h4
    · exact Nat.not_dvd_of_pos_of_lt hl lp h')
  have same : J(-(4*(l : ℤ)) | a) = J((p : ℤ)^2 | a) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast dvd
  have gc : Int.gcd (p : ℤ) a = 1 := by
    rw [Int.gcd_natCast_natCast]; exact cop.gcd_eq_one
  rw [jacobiSym.sq_one' gc,jacobiSym.neg _ oa,ZMod.χ₄_nat_three_mod_four ha,
      jacobiSym.mul_left,jacobiSym.at_four oa,transfer hmod hs hl dx] at same
  omega

-- Mordell's classes are squares modulo 840. The four primes below 11
-- all have character +1 in these classes.
private theorem small_symbols {p : ℕ} (hmod : p%4 = 1)
    (hc : MordellClass (p%840)) :
    J(2 | p) = 1 ∧ J(3 | p) = 1 ∧ J(5 | p) = 1 ∧ J(7 | p) = 1 := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have om : Odd (p%840) := Nat.odd_iff.mpr (by omega)
  have reduce (q : ℕ) (h : 4*q ∣ 840) :
      J((q : ℤ) | p) = J((q : ℤ) | p%840) := by
    rw [jacobiSym.mod_right' q op,jacobiSym.mod_right' q om,Nat.mod_mod_of_dvd p h]
  change J(((2 : ℕ) : ℤ) | p) = 1 ∧ J(((3 : ℕ) : ℤ) | p) = 1 ∧
         J(((5 : ℕ) : ℤ) | p) = 1 ∧ J(((7 : ℕ) : ℤ) | p) = 1
  rw [reduce 2 (by decide),reduce 3 (by decide),reduce 5 (by decide),reduce 7 (by decide)]
  rcases hc with h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- The fourth route cannot improve any result through round ten on
the six classes. This statement does not depend on the size of the scan. -/
theorem no_small_pair {p l : ℕ} (hp : p.Prime) (hmod : p%4 = 1)
    (hc : MordellClass (p%840)) (big : 10 < p) (hl : 0 < l) (le : l ≤ 10) :
    ¬ PairRoute p l := by
  intro hit
  have bad := pair_nonresidue hp hmod hl (le.trans_lt big) hit
  obtain ⟨h2,h3,h5,h7⟩ := small_symbols hmod hc
  have cases : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 2*2 ∨ l = 5 ∨ l = 2*3 ∨
      l = 7 ∨ l = 2*(2*2) ∨ l = 3*3 ∨ l = 2*5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.one_left,
      h2,h3,h5,h7,one_mul] at bad <;> omega

end ErdosStraus
