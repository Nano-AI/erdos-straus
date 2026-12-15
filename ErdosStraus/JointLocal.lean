module

public import ErdosStraus.ProductFirst
public import ErdosStraus.SplitClasses
import Mathlib.Data.Int.ModEq

/-! Local obstructions for the two searches. The product sign concerns
an arbitrary row D dividing s, including rows with nonminimal s. -/
public section
namespace ErdosStraus.Joint
open scoped NumberTheorySymbols

/-- The product symbol is negative before imposing primality or ordering.
In particular the assertion also applies when w ≥ n. -/
theorem product_sign {n s D w : ℕ} (hs : 0 < s) (one : n%4 = 1)
    (ds : D ∣ s) (dv : w ∣ 4*s*D+1) (hit : 4*s ∣ n+w) :
    J(((s*D : ℕ) : ℤ) | n) = -1 := by
  obtain ⟨k,hk⟩ := hit
  have eq : 4*(s*k) = n+w := by rw [hk,mul_assoc]
  have three : w%4 = 3 := by omega
  have odd := Nat.odd_iff.mpr (by omega : w%2 = 1)
  have dx : s*D ∣ (s*k)^2 := by
    rw [mul_pow,pow_two s]
    exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_left _ ds) _
  have pos := Nat.mul_pos hs (Nat.pos_of_dvd_of_pos ds hs)
  have sign : J(-(4*(((s*D : ℕ) : ℤ))) | w) = J(1 | w) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add,add_comm]
    rw [mul_assoc] at dv
    exact_mod_cast dv
  rw [jacobiSym.neg _ odd,ZMod.χ₄_nat_three_mod_four three,jacobiSym.mul_left,
    jacobiSym.at_four odd,transfer one eq pos dx,jacobiSym.one_left] at sign
  omega

/-- No square unit modulo 4s is a forbidden product class. -/
theorem no_product_square {n s b : ℕ} (hs : 0 < s) (one : n%4 = 1)
    (sq : n ≡ b^2 [MOD 4*s]) : ¬ProductStep n s := by
  rintro ⟨D,ds,w,dv,hit⟩
  have m4 : b^2%4 = 1 := Eq.trans (sq.of_dvd (dvd_mul_right 4 s)).symm one
  have e := product_sign hs m4 ds dv (((sq.add_right w).dvd_iff (dvd_refl _)).mp hit)
  have : NeZero b := ⟨by rintro rfl; simp at m4⟩
  rw [pow_two,jacobiSym.mul_right] at e
  exact (not_lt_of_ge (mul_self_nonneg _)) (e.trans_lt (by decide))

/-- No square modulo 4s−1 is a forbidden split class. -/
theorem no_split_square {n s b : ℕ} (hs : 0 < s)
    (sq : n ≡ b^2 [MOD 4*s-1]) : ¬SplitHit n s := by
  rintro ⟨d,m,prod,hit⟩
  have dv : d ∣ s^2 := ⟨m,prod.symm⟩
  have e := split_class_symbol hs dv (((sq.add_right (4*d)).dvd_iff (dvd_refl _)).mp hit)
  rw [pow_two,Nat.cast_mul,jacobiSym.mul_left] at e
  exact (not_lt_of_ge (mul_self_nonneg _)) (e.trans_lt (by decide))

/-- First successes in the two searches. They need not be equal. -/
@[expose] def FirstSteps (p r t : ℕ) : Prop :=
  ProductStep p r ∧ SplitHit p t ∧
  (∀ s, 0 < s → s < r → ¬ProductStep p s) ∧
  (∀ s, 0 < s → s < t → ¬SplitHit p s)

/-- The prime r reserved for the first product is allowed to divide an
earlier split modulus. The only possible multiple is 3r, and its classes
are incompatible with the prescribed product residue. -/
theorem excluded_split {p r s : ℕ} (hr : r.Prime) (gt : 5 < r)
    (modr : r%12 = 5) (pv : r ∣ p+3) (hs : 0 < s)
    (small : 4*s-1 < 5*r) (dv : r ∣ 4*s-1) : ¬SplitHit p s := by
  obtain ⟨k,hk⟩ := dv
  have sk := Nat.lt_of_mul_lt_mul_left (show r*k < r*5 by omega)
  apply exceptional_split hr gt modr _ pv
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega

/-- Prescribing r | p+3 and 4t−1 | 3p+2 forces both first successes
once the remaining, independent classes have been excluded. -/
theorem first_steps {p r t : ℕ} (hp : p.Prime) (one : p%840 = 1)
    (hr : r.Prime) (gt : 5 < r) (modr : r%12 = 5)
    (hi : 4*t-1 < 5*r) (lt : 4*t-1 < p) (modt : (4*t-1)%24 = 23)
    (pin : r ∣ p+3) (hit : 4*t-1 ∣ 3*p+2)
    (earlyI : ∀ s, 0 < s → s < r → ¬ProductStep p s)
    (earlyII : ∀ s, 0 < s → s < t → ¬r ∣ 4*s-1 → ¬SplitHit p s) :
    FirstSteps p r t ∧ AtProduct r p ∧ PairedAt p t := by
  have cr : r.Coprime 4 := hr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have win : 4*r ∣ p+3 := cr.symm.mul_dvd_of_dvd_of_dvd (by omega) pin
  have pair := paired_of_factor (a := 2) (c := 3) hp (by decide) (by decide)
    (by omega : 0 < t) lt (by omega) (by omega) (by rwa [mul_comm p 3])
  have hitI : ProductStep p r := ⟨1,one_dvd _,3,by omega,win⟩
  have before : ∀ s, 0 < s → s < t → ¬SplitHit p s := by
    intro s hs le
    by_cases d : r ∣ 4*s-1
    · exact excluded_split hr gt modr pin hs (by omega) d
    · exact earlyII s hs le d
  obtain ⟨k,hk⟩ := win
  have eq : 4*(r*k) = p+3 := by rw [hk,mul_assoc]
  have hitD : AtProduct r p :=
    ⟨by omega,3,r*k,by decide,by omega,eq,dvd_pow (dvd_mul_right _ _) (by decide),by omega⟩
  exact ⟨⟨hitI,pair.1,earlyI,before⟩,hitD,pair⟩

/-- When d=r realizes the first product step, it is the least positive
product among all Type I triples. -/
theorem least_product {p r t d : ℕ} (first : FirstSteps p r t) (hit : AtProduct d p) :
    r ≤ d := by
  obtain ⟨_,q,x,_,_,eq,dx,dq⟩ := hit
  have hd := Nat.pos_of_dvd_of_pos dx (pow_pos (by omega) 2)
  obtain ⟨D,dv,deq⟩ := squareStep_split hd
  have hs := (squareStep_spec hd).1
  have prod : ProductStep p (squareStep d hd) := by
    refine ⟨D,dv,q,?_,?_⟩
    · rw [mul_assoc,← deq]
      exact dq
    · rw [← eq]
      exact Nat.mul_dvd_mul_left _ ((squareStep_iff hd _).mp dx)
  have le := Nat.le_of_dvd hd (show squareStep d hd ∣ d from ⟨D,deq⟩)
  exact le_trans (le_of_not_gt fun e => first.2.2.1 _ hs e prod) le

end ErdosStraus.Joint
