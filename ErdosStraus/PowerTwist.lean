module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq

/-!
For a nonsquare base B coprime to m, find an odd multiplier t that is
one modulo m and changes the sign of the quadratic character of B.
The prime of odd valuation in B can be 2.
-/
public section
namespace ErdosStraus.Powers
open scoped NumberTheorySymbols
variable {B m t w q : ℕ}

theorem odd_factor (hb : 1 < B) (ns : ¬ IsSquare B) :
    ∃ q e w : ℕ, q.Prime ∧ Odd e ∧ ¬q ∣ w ∧ B = q^e*w := by
  have ex : ∃ q : ℕ, q.Prime ∧ Odd (B.factorization q) := by
    by_contra! h
    apply ns
    apply Nat.isSquare_iff_even_factorization.mpr
    exact h
  obtain ⟨q,hq,h⟩ := ex
  obtain ⟨e,w,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : B ≠ 0) q hq.ne_one
  have hp : 0 < w := Nat.pos_of_mul_pos_left (show 0 < q^e*w by omega)
  rw [eq,Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hp.ne',
      Finsupp.add_apply,hq.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at h
  exact ⟨q,e,w,hq,h,nd,eq⟩

private theorem twist_at (hq : q.Prime)
    (cw : q.Coprime w) (cm : q.Coprime m) :
    ∃ t : ℕ, t ≡ 1 [MOD 4*w*m] ∧ J((q : ℤ) | t) = -1 := by
  by_cases two : q = 2
  · subst q
    have om := Nat.odd_iff.mp (Nat.coprime_two_left.mp cm)
    have ow := Nat.odd_iff.mp (Nat.coprime_two_left.mp cw)
    refine ⟨4*w*m+1,?_,?_⟩
    · show (4*w*m+1)%(4*w*m) = 1%(4*w*m)
      rw [Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod]
    · rw [Nat.cast_two,show 4*w*m+1 = 4*(w*m)+1 by ring]
      have sign := Nat.odd_iff.mp (Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr ow,Nat.odd_iff.mpr om⟩)
      rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
      split_ifs <;> omega
  have : Fact q.Prime := ⟨hq⟩
  have odd := hq.odd_of_ne_two two
  have cq : q.Coprime (4*w*m) := ((odd.coprime_two_right.pow_right 2).mul_right cw).mul_right cm
  obtain ⟨z,nz⟩ := FiniteField.exists_nonsquare
    (F := ZMod q) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨t,ez,e⟩ := Nat.chineseRemainder cq z.val 1
  have four : t%4 = 1 := by
    have h := e.of_dvd (show 4 ∣ 4*w*m by exact dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
    exact h
  refine ⟨t,e,?_⟩
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' odd four,
      ← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff',
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ez,ZMod.natCast_zmod_val]
  exact nz

/-- The character of B is nontrivial even on the class 1 modulo m. -/
theorem sign_twist (hb : 1 < B) (ns : ¬ IsSquare B) (cop : B.Coprime m) :
    ∃ t : ℕ, Odd t ∧ t ≡ 1 [MOD m] ∧ J((B : ℤ) | t) = -1 := by
  obtain ⟨q,e,w,hq,oe,nd,eq⟩ := odd_factor hb ns
  have hw := Nat.pos_of_mul_pos_left (show 0 < q^e*w by omega)
  have qe : e ≠ 0 := by intro h; simp [h] at oe
  have d : q ∣ B := by rw [eq]; exact dvd_trans (dvd_pow_self q qe) (dvd_mul_right _ _)
  have cm := Nat.Coprime.coprime_dvd_left d cop
  obtain ⟨t,rem,neg⟩ := twist_at hq (hq.coprime_iff_not_dvd.mpr nd) cm
  have tm := rem.of_dvd (dvd_mul_left m (4*w))
  have tw := rem.of_dvd (dvd_mul_right (4*w) m)
  have four : t%4 = 1 := tw.of_dvd (dvd_mul_right 4 w)
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have jw : J((w : ℤ) | t) = 1 := by
    have u : t%(4*w) = 1 := (show t%(4*w)=1%(4*w) from tw).trans (Nat.mod_eq_of_lt (by omega))
    rw [jacobiSym.mod_right' w ot,u,jacobiSym.one_right]
  refine ⟨t,ot,tm,?_⟩
  rw [eq,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left,
      neg,oe.neg_one_pow,jw,mul_one]

end ErdosStraus.Powers
